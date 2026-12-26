module

public import CoreLean.GridHol
public import CoreLean.WilsonLoop.Core.TowerChart
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs

/-!
# Reading a bounded box on a reference torus

`exists_piValMinAbs_mul_add_blockOffset` decomposes offsets in a box into cell
coordinates and offsets in the cell. The same signed representatives work for
every reference torus larger than the stated bound.  `sum_site_eq_of_local` compares the sums over
two such tori of functions which are supported in the box and agree there.

Supplement `S-sec:symbols` ("Cosets", "Symbols"), Core `def:grids`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- Decompose an integer offset into a cell and a point in the cell, with a bound
on the cell coordinate (Supplement `S-sec:symbols`, "Cosets"). -/
theorem exists_eq_mul_add_blockOffset {s : ℕ} (hs : 0 < s) (z : ℤ) :
    ∃ (p : ℤ) (t : Fin s), z = s * p + blockOffset s t ∧ |p| ≤ |z| + s := by
  let a : ℤ := z + ((s - 1) / 2 : ℕ)
  have hs' : 0 < (s : ℤ) := by omega
  have h₀ := Int.emod_nonneg a hs'.ne'
  have h₁ := Int.emod_lt_of_pos a hs'
  refine ⟨a / s, ⟨(a % s).toNat, by omega⟩, ?_, GridMaps.abs_ediv_le hs' ?_⟩
  · have e := Int.emod_add_mul_ediv a s
    simp only [blockOffset, Int.toNat_of_nonneg h₀]
    dsimp [a] at *
    omega
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by omega : 1 ≤ (s : ℤ)))
    unfold a
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by positivity)]
    omega

/-- **Offsets in a box in cell coordinates** (Supplement `S-sec:symbols`, "Cosets").
When the reference side `K` exceeds twice the bound on the cell displacements,
their signed representatives recover the integer displacements exactly. -/
theorem exists_piValMinAbs_mul_add_blockOffset {ι : Type*} {s R K : ℕ} [NeZero K]
    (hs : 0 < s) (hK : 2 * (R + s) < K) (z : ι → ℤ) (hz : ∀ i, |z i| ≤ R) :
    ∃ (p : ι → ℤ) (t : ι → Fin s), (∀ i, z i = s * p i + blockOffset s (t i)) ∧
      ZMod.piValMinAbs (fun i ↦ (p i : ZMod K)) = p := by
  choose p t hp ht using fun i ↦ exists_eq_mul_add_blockOffset hs (z i)
  refine ⟨p, t, hp, ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ ?_⟩
  have := ht i
  have hz' := hz i
  omega

open LatticePaths in
/-- **A sum over a torus of a function supported near a point** can be read on another torus which
contains the support without overlap. -/
theorem sum_site_eq_of_local {K K' r : ℕ} [NeZero K] [NeZero K'] {M : Type*} [AddCommMonoid M]
    (hK : 2 * r < K) (hK' : 2 * r < K') {a : Site K} {a' : Site K'} {F : Site K → M}
    {F' : Site K' → M}
    (h : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ (r : ℤ)) → F (ofs a k) = F' (ofs a' k))
    (hF : ∀ p, F p ≠ 0 → ∃ k : Fin 4 → ℤ, (∀ i, |k i| ≤ (r : ℤ)) ∧ ofs a k = p)
    (hF' : ∀ p, F' p ≠ 0 → ∃ k : Fin 4 → ℤ, (∀ i, |k i| ≤ (r : ℤ)) ∧ ofs a' k = p) :
    ∑ p, F p = ∑ p, F' p := by
  classical
  let B := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(r : ℤ)) r
  have hB (k : Fin 4 → ℤ) : k ∈ B ↔ ∀ i, |k i| ≤ (r : ℤ) := by
    simp [B, Fintype.mem_piFinset, abs_le]
  have key {K : ℕ} [NeZero K] (hK : 2 * r < K) (a : Site K) (F : Site K → M)
      (hF : ∀ p, F p ≠ 0 → ∃ k : Fin 4 → ℤ, (∀ i, |k i| ≤ (r : ℤ)) ∧ ofs a k = p) :
      ∑ k ∈ B, F (ofs a k) = ∑ p, F p := by
    refine Finset.sum_of_injOn (ofs a) (fun k hk k' hk' he ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ hp ↦ ?_) fun _ _ ↦ rfl
    · have hk := (hB k).1 hk
      have hk' := (hB k').1 hk'
      have he' : (fun i ↦ (k i : ZMod K)) = fun i ↦ (k' i : ZMod K) := add_left_cancel he
      have e := ZMod.piValMinAbs_intCast_of_two_mul_abs_lt (n := K) (w := k)
        fun i ↦ by have := hk i; omega
      have e' := ZMod.piValMinAbs_intCast_of_two_mul_abs_lt (n := K) (w := k')
        fun i ↦ by have := hk' i; omega
      rw [← e, he', e']
    · by_contra hne
      obtain ⟨k, hk, rfl⟩ := hF p hne
      exact hp ⟨k, (hB k).2 hk, rfl⟩
  rw [← key hK a F hF, ← key hK' a' F' hF']
  exact Finset.sum_congr rfl fun k hk ↦ h k ((hB k).1 hk)

end CoreLean.WilsonLoop
