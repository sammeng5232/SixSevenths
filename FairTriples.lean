import Std

/-!
Two nine-good instances of the 1-of-best-3 problem.
The two populations have independent, arbitrary natural-number multiplicities.
A split maps an item to true if it goes to the first group, false otherwise.
The proofs include the actual splits. No enumeration of possible vote counts.
This file proves the two finite templates, not the combinatorial reduction.
-/
namespace FairTriples

abbrev Good := Fin 9
abbrev Index := Fin 13
abbrev Votes := Index → Nat
abbrev Wishes := Index → Good × Good × Good
abbrev Split := Good → Bool

def total (w : Votes) : Nat :=
  0 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12

def loss (H : Wishes) (w : Votes) (p : Split) (other : Bool) :=
  total fun i =>
    let t := H i
    if p t.1 == other && p t.2.1 == other && p t.2.2 == other then w i else 0

def Fair (H : Wishes) (r b : Votes) :=
  ∃ p : Split, 7 * loss H r p false ≤ total r ∧ 7 * loss H b p true ≤ total b

def X : Wishes := fun i =>
  ([(0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8),
    (0,4,8), (1,5,6), (2,3,7), (0,5,7), (1,3,8), (2,4,6),
    (0,1,3)] : List (Good × Good × Good))[i.val]'i.isLt

def Y : Wishes := fun i =>
  ([(1,2,3), (1,2,4), (0,2,5), (0,2,6), (0,1,7), (0,1,8),
    (0,3,4), (1,5,6), (2,7,8), (3,5,7), (3,6,8), (4,5,8),
    (4,6,7)] : List (Good × Good × Good))[i.val]'i.isLt

private def side (a : List Nat) : Split := fun i => a.contains i.val

private def high (w : Votes) (x : Nat) : Prop := total w < 7 * x

private theorem fails {H r b} (bad : ¬ Fair H r b) (p : Split) :
    high r (loss H r p false) ∨ high b (loss H b p true) := by
  by_cases hr : 7 * loss H r p false ≤ total r
  · exact .inr (Nat.lt_of_not_ge (fun hb => bad ⟨p,hr,hb⟩))
  · exact .inl (Nat.lt_of_not_ge hr)

-- Place four goods on the first side, or reverse the same split.
-- If the four contain no triple, the opposite side must give a large loss.
private theorem cap {H r b} (bad : ¬ Fair H r b)
    (a : List Nat) (i j : Index)
    (hr : loss H r (side a) false = 0 + r i + r j)
    (hb : loss H b (side a) true = 0)
    (hr' : loss H r (fun v => !(side a v)) false = 0)
    (hb' : loss H b (fun v => !(side a v)) true = 0 + b i + b j) :
    high r (r i + r j) ∧ high b (b i + b j) := by
  have h := fails bad (side a)
  have h' := fails bad (fun v => !(side a v))
  rw [hr,hb] at h
  rw [hr',hb'] at h'
  unfold high at *
  omega

private theorem cut {H r b} (bad : ¬ Fair H r b)
    (a : List Nat) (i j : Index)
    (hr : loss H r (fun v => !(side a v)) false = 0 + r i)
    (hb : loss H b (fun v => !(side a v)) true = 0 + b j) :
    high r (r i) ∨ high b (b j) := by
  have h := fails bad (fun v => !(side a v))
  simpa only [hr,hb,Nat.zero_add] using h

-- Among a,b,c at most one is heavy. Otherwise take the other pair
-- (the remaining one of a,b,c together with d) and all four outside pairs.
private def Sparse (w : Votes) (a b c : Index) : Prop :=
  ¬ (high w (w a) ∧ high w (w b)) ∧
  ¬ (high w (w a) ∧ high w (w c)) ∧
  ¬ (high w (w b) ∧ high w (w c))

private theorem sparse_of_budget {w : Votes} (a b c d : Index)
    (budget : 7 * (w a + w b + w c + w d) < 3 * total w)
    (ha : high w (w a + w d)) (hb : high w (w b + w d))
    (hc : high w (w c + w d)) : Sparse w a b c := by
  unfold Sparse high at *
  omega

private theorem cycle {r b : Votes} {i j k : Index}
    (hr : Sparse r i j k) (hb : Sparse b i j k)
    (p : high r (r i) ∨ high b (b j))
    (q : high r (r j) ∨ high b (b k))
    (s : high r (r k) ∨ high b (b i)) : False := by
  unfold Sparse at hr hb
  rcases p with p | p <;> rcases q with q | q <;> rcases s with s | s
  · exact hr.1 ⟨p,q⟩
  · exact hr.1 ⟨p,q⟩
  · exact hr.2.1 ⟨p,s⟩
  · exact hb.2.1 ⟨s,q⟩
  · exact hr.2.2 ⟨q,s⟩
  · exact hb.1 ⟨s,p⟩
  · exact hb.2.2 ⟨p,q⟩
  · exact hb.2.2 ⟨p,q⟩

set_option maxHeartbeats 2000000

theorem fair_X (r b : Votes) : Fair X r b := by
  apply Classical.byContradiction
  intro bad
  have h₁ := cap bad [1,2,5,7] 3 6 rfl rfl rfl rfl
  have h₂ := cap bad [1,3,4,6] 5 9 rfl rfl rfl rfl
  have h₃ := cap bad [0,2,4,7] 7 10 rfl rfl rfl rfl
  have h₄ := cap bad [0,1,5,8] 8 11 rfl rfl rfl rfl
  have ha := cap bad [3,5,6,8] 0 4 rfl rfl rfl rfl
  have hb := cap bad [0,2,6,8] 1 4 rfl rfl rfl rfl
  have hc := cap bad [0,2,3,5] 2 4 rfl rfl rfl rfl
  have sparse (w : Votes)
      (u : high w (w 3 + w 6)) (v : high w (w 5 + w 9))
      (z : high w (w 7 + w 10)) (t : high w (w 8 + w 11))
      (i : high w (w 0 + w 4)) (j : high w (w 1 + w 4))
      (k : high w (w 2 + w 4)) : Sparse w 0 1 2 := by
    apply sparse_of_budget 0 1 2 4 _ i j k
    unfold high at u v z t
    unfold total at u v z t ⊢
    omega
  exact cycle (sparse r h₁.1 h₂.1 h₃.1 h₄.1 ha.1 hb.1 hc.1)
    (sparse b h₁.2 h₂.2 h₃.2 h₄.2 ha.2 hb.2 hc.2)
    (cut bad [0,1,2,8] 0 1 rfl rfl)
    (cut bad [2,3,4,5] 1 2 rfl rfl)
    (cut bad [3,6,7,8] 2 0 rfl rfl)

theorem fair_Y (r b : Votes) : Fair Y r b := by
  apply Classical.byContradiction
  intro bad
  have h₁ := cap bad [0,6,7,8] 0 1 rfl rfl rfl rfl
  have h₂ := cap bad [1,4,7,8] 2 3 rfl rfl rfl rfl
  have h₃ := cap bad [2,3,5,8] 4 12 rfl rfl rfl rfl
  have h₄ := cap bad [2,4,5,7] 5 10 rfl rfl rfl rfl
  have ha := cap bad [1,2,6,8] 6 9 rfl rfl rfl rfl
  have hb := cap bad [0,2,4,8] 7 9 rfl rfl rfl rfl
  have hc := cap bad [0,1,4,6] 8 9 rfl rfl rfl rfl
  have sparse (w : Votes)
      (u : high w (w 0 + w 1)) (v : high w (w 2 + w 3))
      (z : high w (w 4 + w 12)) (t : high w (w 5 + w 10))
      (i : high w (w 6 + w 9)) (j : high w (w 7 + w 9))
      (k : high w (w 8 + w 9)) : Sparse w 6 7 8 := by
    apply sparse_of_budget 6 7 8 9 _ i j k
    unfold high at u v z t
    unfold total at u v z t ⊢
    omega
  exact cycle (sparse r h₁.1 h₂.1 h₃.1 h₄.1 ha.1 hb.1 hc.1)
    (sparse b h₁.2 h₂.2 h₃.2 h₄.2 ha.2 hb.2 hc.2)
    (cut bad [0,3,4,8] 6 7 rfl rfl)
    (cut bad [1,4,5,6] 7 8 rfl rfl)
    (cut bad [2,6,7,8] 8 6 rfl rfl)

#print axioms fair_X
#print axioms fair_Y
end FairTriples
