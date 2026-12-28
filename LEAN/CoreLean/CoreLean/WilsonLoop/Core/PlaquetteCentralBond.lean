module

public import CoreLean.WilsonLoop.Core.PlaquetteBonds
public import CoreLean.WilsonLoop.Core.UnitAverage

/-!
# The central bonds on a plaquette

The central bond `b_0(c)` of a bond `c = (μ, y)` of the block lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`(ii)) starts at `L y + ⌊L/2⌋ e_μ`, so
that the coordinates of its first end modulo `L` are `⌊L/2⌋` in the direction `μ` and `0` in the
others.  Hence a plaquette of the unit lattice has at most one central bond, for an odd `L ≥ 3`: two
parallel bonds of a plaquette differ by a unit vector transversal to them, and two orthogonal ones
would give `⌊L/2⌋ ≡ 0` or `⌊L/2⌋ ≡ -1`.

If a plaquette has the central bond of `c`, the shift of this bond by a unit vector `e_σ` orthogonal
to the plaquette is a bond which crosses from the block `B^1(c_-)` to the block `B^1(c_+)`, is not a
central bond, and is not a bond of the plaquette.  Its fluctuation moves the central bond and no
other bond of the plaquette, which is the use in `Core/FluctuationPlaquette.lean`.

## Main definitions

* `plaqPosBond μ ν x k`: the `k`-th bond of the plaquette `p_{μν}(x)`.

## Main statements

* `plaqPosBond_injective`: the four bonds of a plaquette are different.
* `castHom_unitCentralBond_snd`: the first end of a central bond modulo `L`.
* `eq_of_plaqPosBond_eq_unitCentralBond`: a plaquette has at most one central bond.
* `exists_crossing_of_plaqPosBond_eq_unitCentralBond`: the crossing bond beside the central bond of
  a plaquette.

## References

* Core `def:configurations`, `def:step-setting`(ii), `def:coordinate-setting`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

/-! ### The bonds of a plaquette -/

section Bonds

variable {n : ℕ} {μ ν : Fin 4}

/-- **The `k`-th bond of the plaquette `p_{μν}(x)`**, a positive bond: `(μ, x)`, `(ν, x + e_μ)`,
`(μ, x + e_ν)`, `(ν, x)` (`plaqDir`, `plaqSite`), without the orientation in which `∂p_{μν}(x)` runs
through it (`CoreLean.plaqBond` has the bonds of the path). -/
def plaqPosBond (μ ν : Fin 4) (x : Site n) (k : Fin 4) : Fin 4 × Site n :=
  (plaqDir μ ν k, x + plaqSite n μ ν k)

/-- The bonds of a plaquette `p_{μν}(x)` do not leave `x` in the directions other than `μ`, `ν`. -/
theorem plaqPosBond_snd_apply_of_ne (x : Site n) (k : Fin 4) {σ : Fin 4} (hμ : σ ≠ μ) (hν : σ ≠ ν) :
    (plaqPosBond μ ν x k).2 σ = x σ := by
  fin_cases k <;> simp [plaqPosBond, unit, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hν]

/-- **The four bonds of a plaquette are different**, on a lattice with at least two sites per
side. -/
theorem plaqPosBond_injective (hn : 1 < n) (h : μ ≠ ν) (x : Site n) :
    Function.Injective (plaqPosBond μ ν x) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hu (ρ : Fin 4) : unit n ρ ≠ 0 := fun e ↦ by simpa [unit] using congrFun e ρ
  intro k k' e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  have h2 := add_left_cancel h2
  fin_cases k <;> fin_cases k' <;> simp_all [plaqPosBond, eq_comm]

end Bonds

/-! ### The central bonds -/

section Central

variable {L m : ℕ} {μ ν : Fin 4}

/-- **The first end of a central bond modulo `L`** (Core, `def:step-setting`(ii)): `⌊L/2⌋` in the
direction of the bond, `0` in the others. -/
theorem castHom_unitCentralBond_snd (L : ℕ) (c : Fin 4 × Site m) (σ : Fin 4) :
    ZMod.castHom (dvd_mul_right L m) (ZMod L) ((unitCentralBond L c).2 σ) =
      if σ = c.1 then ((L / 2 : ℕ) : ZMod L) else 0 := by
  rw [unitCentralBond_snd_eq]
  simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self,
    zero_mul, zero_add]
  split_ifs <;> simp

private theorem half_add_ne_zero (hL : Odd L) (hL3 : 3 ≤ L) {s : ℕ} (hs : s ≤ 1) :
    ((L / 2 : ℕ) : ZMod L) + s ≠ 0 := by
  rw [← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := Nat.two_mul_div_two_add_one_of_odd hL
  omega

/-- **A plaquette has at most one central bond** (Core, `def:step-setting`(ii)), for an odd
`L ≥ 3`. -/
theorem eq_of_plaqPosBond_eq_unitCentralBond (hL : Odd L) (hL3 : 3 ≤ L) (h : μ ≠ ν)
    {x : Site (L * m)} {k k' : Fin 4} {c c' : Fin 4 × Site m}
    (hk : plaqPosBond μ ν x k = unitCentralBond L c)
    (hk' : plaqPosBond μ ν x k' = unitCentralBond L c') : k = k' := by
  have : Fact (1 < L) := ⟨by omega⟩
  have key {k : Fin 4} {c : Fin 4 × Site m} (hk : plaqPosBond μ ν x k = unitCentralBond L c)
      (σ : Fin 4) : ZMod.castHom (dvd_mul_right L m) (ZMod L) (x σ) +
        ZMod.castHom (dvd_mul_right L m) (ZMod L) (plaqSite (L * m) μ ν k σ) =
        if σ = plaqDir μ ν k then ((L / 2 : ℕ) : ZMod L) else 0 := by
    have e := castHom_unitCentralBond_snd L c σ
    rw [← hk] at e
    rw [← map_add, show plaqDir μ ν k = c.1 from congrArg Prod.fst hk]
    exact e
  have h0 := half_add_ne_zero hL hL3 (s := 0) (by omega)
  have h1 := half_add_ne_zero hL hL3 (s := 1) (by omega)
  have a := key hk μ
  have b := key hk ν
  have a' := key hk' μ
  have b' := key hk' ν
  fin_cases k <;> fin_cases k' <;>
    simp_all [unit, h.symm]

/-- **The crossing bond beside the central bond of a plaquette** (Core, `def:step-setting`(ii),
`def:average`): if the `k`-th bond of the plaquette `p_{μν}(x)` is the central bond of `c`, there
is a bond `(c_μ, L c_- + v)`, `v` an offset of the block with `v = ⌊L/2⌋` in the direction of `c`,
which crosses from the block of `c_-` to that of `c_+`, is not a central bond, and is not a bond of
the plaquette: the shift of the central bond by a unit vector orthogonal to the plaquette. -/
theorem exists_crossing_of_plaqPosBond_eq_unitCentralBond (hL3 : 3 ≤ L) (hm : m ≠ 0)
    {x : Site (L * m)} {k : Fin 4} {c : Fin 4 × Site m}
    (hk : plaqPosBond μ ν x k = unitCentralBond L c) :
    ∃ v : Fin 4 → ℤ, AxialReference.InM (L / 2) v ∧ v c.1 = (L / 2 : ℕ) ∧
      (∀ c', unitCentralBond L c' ≠ (c.1, ofs (scaleSite L c.2) v)) ∧
      ∀ k', plaqPosBond μ ν x k' ≠ (c.1, ofs (scaleSite L c.2) v) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have : Fact (1 < L * m) := ⟨by nlinarith [Nat.pos_of_ne_zero hm]⟩
  obtain ⟨σ, hσμ, hσν⟩ := (by decide : ∀ μ ν : Fin 4, ∃ σ : Fin 4, σ ≠ μ ∧ σ ≠ ν) μ ν
  have hσc : σ ≠ c.1 := by
    rw [← show plaqDir μ ν k = c.1 from congrArg Prod.fst hk]
    fin_cases k <;> simp [hσμ, hσν]
  have hs : ofs (scaleSite L c.2) (Pi.single c.1 ((L / 2 : ℕ) : ℤ) + Pi.single σ 1) =
      (unitCentralBond L c).2 + unit (L * m) σ := by
    have e := unitCentralBond_snd_add_nsmul (L := L) c 0
    rw [zero_smul, add_zero, add_zero] at e
    rw [ofs_add_single, one_smul, e]
  refine ⟨Pi.single c.1 ((L / 2 : ℕ) : ℤ) + Pi.single σ 1, fun ρ ↦ ?_, ?_, fun c' e ↦ ?_,
    fun k' e ↦ ?_⟩
  · by_cases h1 : ρ = c.1
    · subst h1
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hσc.symm]
      omega
    · by_cases h2 : ρ = σ
      · subst h2
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1]
        omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        omega
  · simp [Pi.single_eq_of_ne hσc.symm]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
    have h3 := castHom_unitCentralBond_snd L c' σ
    rw [h2, hs] at h3
    simp only [Pi.add_apply, map_add] at h3
    have hσc' : σ ≠ c'.1 := fun h ↦ hσc (h.trans h1)
    rw [castHom_unitCentralBond_snd] at h3
    simp [hσc, hσc', unit] at h3
  · have h2 := congrFun (congrArg Prod.snd e) σ
    have h3 := congrFun (congrArg Prod.snd hk) σ
    rw [plaqPosBond_snd_apply_of_ne x _ hσμ hσν] at h2 h3
    rw [hs] at h2
    simp only [Pi.add_apply] at h2
    rw [← h3, left_eq_add] at h2
    simp [unit] at h2

end Central

end CoreLean.WilsonLoop
