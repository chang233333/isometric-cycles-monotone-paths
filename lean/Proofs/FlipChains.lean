import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

open scoped BigOperators

namespace MonotoneFlip

variable {F E : Type*}

/-- The ordered pair lists the positive and negative incident facets of an oriented edge. -/
def boundary (incidence : E → F × F) (chain : F → ℤ) : E → ℤ :=
  fun e => chain (incidence e).1 - chain (incidence e).2

def adjacent (incidence : E → F × F) (a b : F) : Prop :=
  ∃ e, (incidence e).1 = a ∧ (incidence e).2 = b

theorem boundary_eq_iff_difference_constant [Nonempty F] (incidence : E → F × F)
    (connected : ∀ a b, Relation.EqvGen (adjacent incidence) a b)
    (d c : F → ℤ) :
    boundary incidence d = boundary incidence c ↔
      ∃ k : ℤ, ∀ f, d f = c f + k := by
  constructor
  · intro h
    have step (a b : F) (hab : adjacent incidence a b) : d a - c a = d b - c b := by
      obtain ⟨e, he₁, he₂⟩ := hab
      have he := congrFun h e
      simp only [boundary, he₁, he₂] at he
      omega
    have across (a b : F) (hab : Relation.EqvGen (adjacent incidence) a b) :
        d a - c a = d b - c b := by
      induction hab with
      | rel a b hab => exact step a b hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let f₀ : F := Classical.choice inferInstance
    refine ⟨d f₀ - c f₀, fun f => ?_⟩
    have hf := across f f₀ (connected f f₀)
    omega
  · rintro ⟨k, hk⟩
    funext e
    simp only [boundary, hk]
    omega

variable [Fintype F] [DecidableEq F]

def mass (c : F → ℤ) : ℕ := ∑ f, (c f).natAbs

def facetTerm (f : F) (s : ℤ) : F → ℤ :=
  fun j => if j = f then s else 0

def flipChain (flips : List (F × ℤ)) : F → ℤ :=
  (flips.map (fun fs => facetTerm fs.1 fs.2)).sum

omit [DecidableEq F] in
private theorem mass_add_le (c d : F → ℤ) : mass (c + d) ≤ mass c + mass d := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  exact Int.natAbs_add_le (c f) (d f)

private theorem mass_facetTerm (f : F) (s : ℤ) : mass (facetTerm f s) = s.natAbs := by
  have h (j : F) : (facetTerm f s j).natAbs = if j = f then s.natAbs else 0 := by
    by_cases hj : j = f <;> simp [facetTerm, hj]
  simp [mass, h]

theorem flipChain_mass_le (flips : List (F × ℤ))
    (hflip : ∀ p ∈ flips, p.2.natAbs = 1) : mass (flipChain flips) ≤ flips.length := by
  induction flips with
  | nil => simp [flipChain, mass]
  | cons p ps ih =>
    have hp := hflip p (by simp)
    have hps := ih (fun q hq => hflip q (List.mem_cons_of_mem _ hq))
    change mass (facetTerm p.1 p.2 + flipChain ps) ≤ ps.length + 1
    have h := mass_add_le (facetTerm p.1 p.2) (flipChain ps)
    rw [mass_facetTerm, hp] at h
    omega

omit [DecidableEq F] in
private theorem mass_of_unit_support (c : F → ℤ) (facets : Finset F)
    (hin : ∀ f ∈ facets, (c f).natAbs = 1) (hout : ∀ f ∉ facets, c f = 0) :
    mass c = facets.card := by
  unfold mass
  rw [← Finset.sum_subset (Finset.subset_univ facets)
    (fun f _ hf => by simp [hout f hf])]
  rw [Finset.sum_congr rfl hin]
  simp

/-- Any replacement flip sequence is at least as long as the shorter arc. -/
theorem independent_face_segment [Nonempty F] (incidence : E → F × F)
    (connected : ∀ a b, Relation.EqvGen (adjacent incidence) a b)
    (facets : Finset F) (c : F → ℤ)
    (hin : ∀ f ∈ facets, (c f).natAbs = 1) (hout : ∀ f ∉ facets, c f = 0)
    (flips : List (F × ℤ)) (hflip : ∀ p ∈ flips, p.2.natAbs = 1)
    (hboundary : boundary incidence (flipChain flips) = boundary incidence c) :
    min facets.card (Fintype.card F - facets.card) ≤ flips.length := by
  have hlen := flipChain_mass_le flips hflip
  obtain ⟨k, hk⟩ := (boundary_eq_iff_difference_constant incidence connected _ _).mp hboundary
  by_cases h0 : k = 0
  · have he : flipChain flips = c := funext (fun f => by simp [hk f, h0])
    rw [he, mass_of_unit_support c facets hin hout] at hlen
    exact (min_le_left _ _).trans hlen
  · let rest : Finset F := Finset.univ \ facets
    have hcard : rest.card = Fintype.card F - facets.card := by
      simpa [rest] using Finset.card_sdiff_of_subset (Finset.subset_univ facets)
    have hrest : rest.card ≤ mass (flipChain flips) := calc
      rest.card = ∑ _f ∈ rest, (1 : ℕ) := by simp
      _ ≤ ∑ f ∈ rest, (flipChain flips f).natAbs := by
        apply Finset.sum_le_sum
        intro f hf
        have hfn : f ∉ facets := (Finset.mem_sdiff.mp hf).2
        rw [hk f, hout f hfn, zero_add]
        exact Int.natAbs_pos.mpr h0
      _ ≤ mass (flipChain flips) := Finset.sum_le_sum_of_subset (Finset.subset_univ rest)
    rw [← hcard]
    exact (min_le_right _ _).trans (hrest.trans hlen)

theorem vertex_lower_bound {n edges facets : ℕ}
    (degree : 3 * n ≤ 2 * edges) (euler : n + facets = edges + 2) :
    (n + 5) / 4 ≤ facets / 2 := by omega

theorem prism_attains (k : ℕ) : (2 * k + 5) / 4 = (k + 2) / 2 := by omega

theorem wedge_attains (k : ℕ) (hk : 1 ≤ k) :
    (2 * k - 1 + 5) / 4 = (k + 2) / 2 := by omega

#print axioms boundary_eq_iff_difference_constant
#print axioms independent_face_segment
#print axioms vertex_lower_bound
#print axioms prism_attains
#print axioms wedge_attains

end MonotoneFlip
