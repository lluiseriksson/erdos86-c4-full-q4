import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Closed 4-Walks in Hypercubes `Q_n` Lie Inside `Q_2`-Faces

Along any closed walk of length `4` in `Q_n = (Fin n → Bool)`, every coordinate flipped
must appear an even number of times (at least `2`). Hence at most `2` distinct coordinates
are flipped, proving every `C_4` in `Q_n` is a `Q_2`-face and therefore lies inside a
`Q_3`-subcube (`n ≥ 3`).
-/

namespace Erdos86C4

/-- Applying a sequence of single-coordinate bit flips `ds : List (Fin n)` to vertex `v`. -/
def applyFlips {n : ℕ} (v : Fin n → Bool) : List (Fin n) → (Fin n → Bool)
  | [] => v
  | c :: cs => applyFlips (Function.update v c (!v c)) cs

/-- Coordinate `i` after `applyFlips v ds` equals `xor (v i) ((ds.count i) % 2 == 1)`. -/
lemma applyFlips_coord {n : ℕ} (v : Fin n → Bool) (ds : List (Fin n)) (i : Fin n) :
    applyFlips v ds i = xor (v i) ((ds.count i) % 2 == 1) := by
  induction ds generalizing v with
  | nil => simp [applyFlips]
  | cons c cs ih =>
    rw [applyFlips, ih]
    by_cases h : i = c
    · subst h
      simp only [Function.update_self, List.count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (cs.count i) with hm | hm <;>
        cases v i <;> simp [hm, Nat.add_mod]
    · simp only [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]

/-- Every coordinate appears evenly along any closed walk in `Q_n`. -/
theorem closed_walk_even_count {n : ℕ} (v : Fin n → Bool) (ds : List (Fin n))
    (hclosed : applyFlips v ds = v) (i : Fin n) :
    ds.count i % 2 = 0 := by
  have hcoord := congrFun hclosed i
  rw [applyFlips_coord] at hcoord
  cases hv : v i <;> rw [hv] at hcoord
  · simp at hcoord
    omega
  · simp at hcoord
    omega

/-- **Four-Cycle Face Containment Theorem**:
    Along any closed walk of length `4` in `Q_n`, at most `2` distinct coordinates are
    flipped (so every `C_4` in `Q_n` is a `Q_2`-face, and an edge coloring of `Q_4` or
    `Q_n` is `C_4`-free iff every `Q_3`-subcube is `C_4`-free). -/
theorem closed_walk4_at_most_two_dirs {n : ℕ} (v : Fin n → Bool) (ds : List (Fin n))
    (hlen : ds.length = 4) (hclosed : applyFlips v ds = v) :
    ds.toFinset.card ≤ 2 := by
  have hge2 : ∀ i ∈ ds.toFinset, 2 ≤ ds.count i := by
    intro i hi
    have hmem : i ∈ ds := List.mem_toFinset.mp hi
    have hpos : 0 < ds.count i := List.count_pos_iff.mpr hmem
    have heven := closed_walk_even_count v ds hclosed i
    omega
  have hsum_le : 2 * ds.toFinset.card ≤ ∑ i ∈ ds.toFinset, ds.count i := by
    calc
      2 * ds.toFinset.card = ∑ _i ∈ ds.toFinset, 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ ds.toFinset, ds.count i := Finset.sum_le_sum hge2
  have hsum_eq : ∑ i ∈ ds.toFinset, ds.count i = ds.length := by
    clear hlen hclosed hge2 hsum_le
    induction ds with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a ∈ l
      · have hto : (a :: l).toFinset = l.toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_cons]
          exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
        rw [hto]
        have hmem : a ∈ l.toFinset := List.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ (fun i => l.count i) hmem] at ih
        rw [← Finset.add_sum_erase _ (fun i => (a :: l).count i) hmem]
        simp only [List.count_cons_self]
        have hcongr : ∑ x ∈ l.toFinset.erase a, (a :: l).count x = ∑ x ∈ l.toFinset.erase a, l.count x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          exact List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hx).1)
        rw [hcongr]
        simp only [List.length_cons]
        omega
      · have hto : (a :: l).toFinset = insert a l.toFinset := by
          ext x; simp [List.mem_toFinset]
        have hnot : a ∉ l.toFinset := by simp [List.mem_toFinset, ha]
        rw [hto, Finset.sum_insert hnot, List.count_cons_self, List.count_eq_zero.mpr ha]
        have hcongr : ∑ x ∈ l.toFinset, (a :: l).count x = ∑ x ∈ l.toFinset, l.count x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hne : a ≠ x := fun h => hnot (h ▸ hx)
          exact List.count_cons_of_ne hne
        rw [hcongr, ih, List.length_cons]
        omega
  omega

end Erdos86C4
