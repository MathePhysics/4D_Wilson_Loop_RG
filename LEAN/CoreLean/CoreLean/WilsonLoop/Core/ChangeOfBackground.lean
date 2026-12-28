module

public import CoreLean.SA2d
public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.Core.PairQuad
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary
public import CoreLean.WilsonLoop.GaugeGroup.Adjoint
public import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# Change of the background field — the forms of a second entry and the unit norms

A second entry `𝐉 = D^*_U K + D_U ψ + p` in divergence form over a configuration `U` is one over
another configuration `U'`, with the same `K` and `ψ` and with the remainder
`p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ` (`SecondEntryForms.withConfig`).  If `U' = e^{ia₀c}U`
with a form `c` which is small in the unit, the five numbers `eq:local-divergence-size` with respect
to `U'` are at most a multiple of those with respect to `U`, and conversely: the differences and the
transports along a path of at most `a_j / a₀` bonds are close.  The Core uses this as "we replace
the differences at `U^v` … by those at `U_R`; the remainders are `1`-forms, which we add to `p_R`,
and each of them is at most a multiple of the sum of the numbers of the forms … The same holds for
the transports in the Hölder numbers" (the proof of `prop:third-pair`(iv)), and in the proofs of
`lem:second-pair-frame`(iii) and `lem:frame-admissible`.

## Main definitions

* `AreCloseBackgrounds U U' X T s κ`: the transports of `U` and `U'` along the shortest paths in `X`
  of at most `s` bonds from the sites of `T` differ by at most `κ |x - z|₁ / s` in relative size,
  and shrink no matrix by more than the factor `2`.  The relation is symmetric in `U` and `U'`.

## Main statements

* `areCloseBackgrounds_of_eqOnBondsIn_expMul`: a gauge field `U` and `U' = e^{iac}U` are close with
  `κ = 12ρ`, if `sa‖c‖ ≤ ρ ≤ 1/32` at the bonds near `T`.
* `areCloseBackgrounds_of_norm_sub_le`: two gauge fields are close with `κ = 2ρ`, if
  `s‖U' - U‖ ≤ ρ` there, for any `ρ`.
* `HolderBoundOn.of_areCloseBackgrounds`: the local Hölder bound for the other background.
* `SecondEntryForms.IsFormOf.withConfig`, `SecondEntryForms.IsOfSizeOn.withConfig`: the forms over
  the other background, with the size `(1 + 16κ)γ`.
* `SecondEntryForms.IsOfUnitSizeOn.withConfig_of_areCloseBackgrounds`: the same in the units of the
  sites.
* `SecondEntryForms.IsOfUnitSizeOn.withConfig`, `.withConfig_symm`: the case
  `U' = e^{ia₀c}U` with `a(x)‖c‖ ≤ ρ ≤ 1/32` near `x`, in both directions, with the size
  `(1 + 192ρ)γ`.
* `SecondEntryForms.IsOfUnitSizeOn.withConfig_symm_of_mem_lie`: the case of two gauge fields, with a
  form `c` with values in `𝔤` and any `ρ`, with the size `(1 + 32ρ)γ`.
* `unitNorm_expMul_le`, `unitNorm_le_expMul`: the norm `N(c; x)` for the two backgrounds.
* `sq_mul_abs_gradIncrement_expMul_sub_le`: the increments of the first differences for the two
  backgrounds.

## Implementation notes

* The Core changes between two gauge fields with `a_h‖c‖ ≤ 1` (`prop:third-pair`(iv)) and to a small
  complex move of a gauge field (`lem:frame-admissible`), and hides the constant.  The first case is
  `areCloseBackgrounds_of_norm_sub_le`, which asks for no smallness; in the second one `ρ ≤ 1/32` is
  the radius of `norm_Ad_exp_sub_le`.  The constants depend on no parameter, not even on `N` or `L`,
  since the value of a form at a neighbour is read off the Hölder number of the site itself
  (`Core/HolderNeighbour.lean`), whichever layer contains the neighbour.

## References

* Core `prop:third-pair`(iv), `lem:second-pair-frame`, `lem:frame-admissible`,
  `def:local-divergence-form`, `eq:local-divergence-size`, `eq:unit-norms`, `eq:adjoint-lipschitz`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa SpaceStability

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Close backgrounds -/

/-- **Two configurations with close transports** on `X`, from the sites of `T`, at the scale `s`
(Core, the proof of `prop:third-pair`(iv)): along every shortest path `γ` in `X` from `x ∈ T` to a
site `z` with `|x - z|₁ ≤ s`, `‖Ad_{U(γ)}Z - Ad_{U'(γ)}Z‖ ≤ κ (|x - z|₁ / s) ‖Z‖`, and
`‖Z‖ ≤ 2‖Ad_{U(γ)}Z‖`, `‖Z‖ ≤ 2‖Ad_{U'(γ)}Z‖`. -/
def AreCloseBackgrounds (U U' : Config N n) (X T : Finset (Site n)) (s : ℕ) (κ : ℝ) : Prop :=
  ∀ x ∈ T, ∀ z γ, IsShortest x z γ → d1 x z ≤ s → (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) → ∀ Z : Mat,
    ‖Ad (U.hol γ) Z - Ad (U'.hol γ) Z‖ ≤ κ * ((d1 x z : ℝ) / s) * ‖Z‖ ∧
      ‖Z‖ ≤ 2 * ‖Ad (U.hol γ) Z‖ ∧ ‖Z‖ ≤ 2 * ‖Ad (U'.hol γ) Z‖

namespace AreCloseBackgrounds

variable {U U' : Config N n} {X T : Finset (Site n)} {s : ℕ} {κ : ℝ}

/-- The relation is symmetric. -/
theorem symm (h : AreCloseBackgrounds U U' X T s κ) : AreCloseBackgrounds U' U X T s κ :=
  fun x hx z γ hγ hd hX Z ↦
    let ⟨h₁, h₂, h₃⟩ := h x hx z γ hγ hd hX Z
    ⟨(norm_sub_rev _ _).trans_le h₁, h₃, h₂⟩

/-- **The transports along one bond** which begins in `T`: they differ by at most `κ / s` in
relative size, and that of `U` shrinks no matrix by more than the factor `2`. -/
theorem norm_Ad_val_sub_le [NeZero n] (h : AreCloseBackgrounds U U' X T s κ) (hs : 1 ≤ s)
    (hn : 2 < n) {b : Bond n} (hb : b.site ∈ T) (hX : b.site ∈ X) (hX' : b.plus ∈ X) (Z : Mat) :
    ‖Ad (U.val b) Z - Ad (U'.val b) Z‖ ≤ κ / s * ‖Z‖ ∧ ‖Z‖ ≤ 2 * ‖Ad (U.val b) Z‖ := by
  have h1 := d1_site_plus hn b
  have := h b.site hb b.plus [b] ⟨⟨rfl, trivial⟩, rfl, by simp [h1]⟩ (by omega)
    (fun c hc ↦ by rw [List.mem_singleton.1 hc]; exact ⟨hX, hX'⟩) Z
  simp only [Config.hol, List.map_singleton, List.prod_singleton, h1, Nat.cast_one] at this
  exact ⟨this.1.trans_eq (by ring), this.2.1⟩

end AreCloseBackgrounds

/-- **The bonds of a shortest path in `X`** from `x` to `z` are, up to their orientation, bonds of
`X` which begin not farther from `x` than `z`. -/
private theorem forall_bond_of_isShortest [NeZero n] {X : Finset (Site n)} {x z : Site n}
    {γ : List (Bond n)} (hγ : IsShortest x z γ) (hX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X)
    {P : Bond n → Prop} (h : ∀ μ p, (μ, p) ∈ bondsIn X → d1 x p ≤ d1 x z →
      P ⟨p, μ, true⟩ ∧ P ⟨p + unit _ μ, μ, false⟩) : ∀ b ∈ γ, P b := fun b hb ↦ by
  obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
  obtain ⟨hb₁, hb₂⟩ := hX b hb
  obtain ⟨p, μ, σ⟩ := b
  cases σ with
  | true => exact (h μ p (mem_bondsIn.2 ⟨hb₁, hb₂⟩) (h₁ ▸ Nat.le_add_right _ _)).1
  | false =>
    have := (h μ (p - unit _ μ) (mem_bondsIn.2 ⟨hb₂, by simpa using hb₁⟩)
      (h₂ ▸ Nat.le_add_right _ _)).2
    rwa [sub_add_cancel] at this

/-- **Two gauge fields are close backgrounds**, without a condition on the size of their difference
(Core, the proof of `prop:third-pair`(iv), where it is at most `1` in the unit): if both have their
values in `G` on the bonds of `X` and `s‖U' - U‖ ≤ ρ` at the bonds of `X` which begin within the
distance `s` of a site of `T`.  For `U = e^{iaA}` and `U' = e^{iaA'}` the difference is at most
`a‖A - A'‖` (`CoreLean.norm_expU_sub_expU_le`). -/
theorem areCloseBackgrounds_of_norm_sub_le [NeZero N] [NeZero n] {G : GaugeGroup N}
    {U U' : Config N n} {X T : Finset (Site n)} {s : ℕ} {ρ : ℝ} (hs : 1 ≤ s)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) (hU' : ∀ b ∈ bondsIn X, U' b.1 b.2 ∈ G.carrier)
    (h : ∀ x ∈ T, ∀ b ∈ bondsIn X, d1 x b.2 ≤ s →
      s * ‖(U' b.1 b.2 : Mat) - (U b.1 b.2 : Mat)‖ ≤ ρ) :
    AreCloseBackgrounds U U' X T s (2 * ρ) := fun x hx z γ hγ hd hX Z ↦ by
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hbond : ∀ b ∈ γ, U.val b ∈ G.carrier ∧ U'.val b ∈ G.carrier ∧
      ‖(U'.val b : Mat) - (U.val b : Mat)‖ ≤ ρ / s :=
    forall_bond_of_isShortest hγ hX fun μ p he hp ↦ by
      have h₁ := hU (μ, p) he
      have h₂ := hU' (μ, p) he
      have h₃ : ‖(U' μ p : Mat) - (U μ p : Mat)‖ ≤ ρ / s :=
        (le_div_iff₀' hs₀).2 (h x hx (μ, p) he (hp.trans hd))
      refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
      refine ⟨G.carrier.inv_mem h₁, G.carrier.inv_mem h₂, ?_⟩
      rwa [RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ h₁),
        RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ h₂), ← star_sub, norm_star]
  have hG : U.hol γ ∈ G.carrier := WalkFamilies.hol_mem_G G fun b hb ↦ (hbond b hb).1
  have hG' : U'.hol γ ∈ G.carrier := WalkFamilies.hol_mem_G G fun b hb ↦ (hbond b hb).2.1
  have hhol := Config.norm_hol_sub_hol_le (U := U') (U' := U) (γ := γ) (t := ρ / s)
    (fun b hb ↦ IsU.norm_le_one (G.unitary _ (hbond b hb).2.1))
    (fun b hb ↦ IsU.norm_le_one (G.unitary _ (hbond b hb).1))
    (fun b hb ↦ by rw [norm_sub_rev]; exact (hbond b hb).2.2)
  have hlen : (γ.length : ℝ) = d1 x z := by exact_mod_cast hγ.2.2
  have hZ := norm_nonneg Z
  refine ⟨(norm_Ad_sub_Ad_le (G.unitary _ hG) (G.unitary _ hG') Z).trans ?_,
    by rw [G.opNorm_Ad hG]; linarith, by rw [G.opNorm_Ad hG']; linarith⟩
  rw [hlen] at hhol
  calc _ ≤ 2 * (d1 x z * (ρ / s)) * ‖Z‖ := by gcongr
    _ = _ := by ring

/-- **A gauge field and a move of it are close backgrounds** (Core `eq:adjoint-lipschitz`): for `U`
with values in `G` on the bonds of `X` and `U' = e^{iac}U` there, if `sa‖c‖ ≤ ρ ≤ 1/32` at the bonds
of `X` which begin within the distance `s` of a site of `T`. -/
theorem areCloseBackgrounds_of_eqOnBondsIn_expMul [NeZero N] [NeZero n] {G : GaugeGroup N}
    {U U' : Config N n} {X T : Finset (Site n)} {s : ℕ} {a ρ : ℝ} {c : Form1 N n} (hs : 1 ≤ s)
    (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32) (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (a : ℂ) c U))
    (hc : ∀ x ∈ T, ∀ b ∈ bondsIn X, d1 x b.2 ≤ s → s * (a * ‖c b.1 b.2‖) ≤ ρ) :
    AreCloseBackgrounds U U' X T s (12 * ρ) := fun x hx z γ hγ hd hX Z ↦ by
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hds : (d1 x z : ℝ) ≤ s := by exact_mod_cast hd
  -- the positive bond of a bond of the path, a bond of `X` near `x`
  have key {μ : Fin 4} {p : Site n} (he : (μ, p) ∈ bondsIn X) (hp : d1 x p ≤ d1 x z) :
      ‖(a : ℂ) • c μ p‖ ≤ ρ / s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, le_div_iff₀' hs₀]
    exact hc x hx (μ, p) he (hp.trans hd)
  have hbond : ∀ b ∈ γ, U.val b ∈ G.carrier ∧
      ‖AverageHolo.Yb U ((a : ℂ) • c) b‖ ≤ ρ / s :=
    forall_bond_of_isShortest hγ hX fun μ p he hp ↦ by
      have hUe := hU (μ, p) he
      refine ⟨⟨hUe, ?_⟩, ?_⟩
      · rw [AverageHolo.Yb, ite_eq_left rfl]
        exact key he hp
      · have hUe' : (U μ p)⁻¹ ∈ G.carrier := G.carrier.inv_mem hUe
        simp only [Config.val, AverageHolo.Yb, Bool.false_eq_true, ↓reduceIte,
          add_sub_cancel_right, norm_neg]
        exact ⟨hUe', by rw [G.opNorm_Ad hUe']; exact key he hp⟩
  have hhol : U'.hol γ = (AverageHolo.moveC U ((a : ℂ) • c)).hol γ := by
    rw [Config.hol_congr hU' hX]
    congr 1
    funext μ p
    simp only [expMul, AverageHolo.moveC, Pi.smul_apply, mul_smul]
  have hlen : (γ.length : ℝ) = d1 x z := by exact_mod_cast hγ.2.2
  have hε : (d1 x z : ℝ) * (ρ / s) ≤ ρ :=
    (mul_le_mul_of_nonneg_right hds (by positivity)).trans_eq (by field_simp)
  have hdiff := WalkFamilies.norm_Ad_hol_move_sub_le G U ((a : ℂ) • c) (ε := ρ / s) (by positivity)
    ((div_le_self hρ₀ hs₁).trans hρ) γ (fun b hb ↦ (hbond b hb).1) (fun b hb ↦ (hbond b hb).2)
    (by rw [hlen]; linarith) Z
  rw [← hhol, hlen] at hdiff
  have hG : U.hol γ ∈ G.carrier := WalkFamilies.hol_mem_G G fun b hb ↦ (hbond b hb).1
  have hZ := norm_nonneg Z
  have hd' : ‖Ad (U.hol γ) Z - Ad (U'.hol γ) Z‖ ≤ 12 * ρ * ((d1 x z : ℝ) / s) * ‖Z‖ := by
    rw [norm_sub_rev]
    exact hdiff.trans_eq (by ring)
  refine ⟨hd', by rw [G.opNorm_Ad hG]; linarith, ?_⟩
  have h₁ := norm_le_insert' (Ad (U.hol γ) Z) (Ad (U'.hol γ) Z)
  rw [G.opNorm_Ad hG] at h₁
  have h₂ : 12 * ρ * ((d1 x z : ℝ) / s) * ‖Z‖ ≤ 1 / 2 * ‖Z‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hZ
    have : (d1 x z : ℝ) / s ≤ 1 := div_le_one_of_le₀ hds hs₀.le
    nlinarith
  linarith

/-! ### The local Hölder bound -/

/-- **The Hölder bound for a close background** (Core, the proof of `prop:third-pair`(iv): "the same
holds for the transports in the Hölder numbers"): if the components are at most `m` at the sites of
`T` where their cells lie in `X`, the bound `c` becomes `c + 2κ(m + c)`. -/
theorem HolderBoundOn.of_areCloseBackgrounds [NeZero n] {U U' : Config N n}
    {X T : Finset (Site n)} {s : ℕ} {κ β c m : ℝ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N n} (h : AreCloseBackgrounds U U' X T s κ) (hκ : 0 ≤ κ) (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hn : 4 * s < n) (hcell : ∀ i, (0 : Fin 4 → ℤ) ∈ cell i) (hc : 0 ≤ c)
    (hm : ∀ i, ∀ x ∈ T, (∀ z ∈ cell i, ofs x z ∈ X) → ‖f i x‖ ≤ m)
    (hf : HolderBoundOn U X T s cell f c β) :
    HolderBoundOn U' X T s cell f (c + 2 * κ * (m + c)) β := fun i x z γ hx hz hγ h0 hd hX ↦ by
  have hpath := IsShortest.mem_of_forall_boxHull hγ (by omega) (Or.inl (hcell i))
    (Or.inr ⟨0, hcell i, by simp⟩) hX
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast h0.trans_le hd
  have hd₀ : (0 : ℝ) < d1 x z := by exact_mod_cast h0
  have hq₀ : (0 : ℝ) < (d1 x z : ℝ) / s := by positivity
  have hq₁ : (d1 x z : ℝ) / s ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hs₀.le
  have hq : (d1 x z : ℝ) / s ≤ ((d1 x z : ℝ) / s) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ hβ₁
  have hfx := hm i x hx fun w hw ↦ hX w (subset_boxHull _ (Or.inl hw))
  obtain ⟨h₁, h₂, -⟩ := h x hx z γ hγ hd hpath (f i z)
  have h₃ := hf i x z γ hx hz hγ h0 hd hX
  have hz' : ‖f i z‖ ≤ 2 * (m + c) := by
    have h₄ := norm_le_insert' (Ad (U.hol γ) (f i z)) (f i x)
    have h₅ := h₃.trans (mul_le_of_le_one_right hc (Real.rpow_le_one hq₀.le hq₁ hβ₀))
    linarith
  have e : Ad (U'.hol γ) (f i z) - f i x = (Ad (U.hol γ) (f i z) - f i x) -
      (Ad (U.hol γ) (f i z) - Ad (U'.hol γ) (f i z)) := by abel
  rw [e, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add h₃ (h₁.trans ?_))
  have hmc : 0 ≤ m + c := by linarith [norm_nonneg (f i z)]
  calc κ * ((d1 x z : ℝ) / s) * ‖f i z‖
      ≤ κ * ((d1 x z : ℝ) / s) ^ β * (2 * (m + c)) := by gcongr
    _ = _ := by ring

/-! ### The forms of a second entry -/

namespace SecondEntryForms

variable [NeZero n]

/-- `D^*_U K` has its values in `𝔤^c` at an interior bond of `X`, for `U` with values in `G^c` on
the bonds and `K` in `𝔤^c` on the plaquettes of `X`. -/
theorem Ds2_mem_of_mem_innerBondsIn {G : GaugeGroup N} (hG : G.LieInput) {a : ℂ} {U : Config N n}
    {X : Finset (Site n)} {K : Form2 N n} (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → K μ ν x ∈ G.lieC) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn X) : Ds2 a U K b.1 b.2 ∈ G.lieC := by
  refine (G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_
  split_ifs with hν
  · obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
    obtain ⟨p₀, p₁, -, -⟩ := plaqCorners_subset_iff.1 h₂
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hU (ν, b.2 - unit n ν)
        (mem_bondsIn.2 ⟨p₀, p₁⟩))) (hK _ _ _ h₂)) (hK _ _ _ h₁))
  · exact (G.lieCSubmodule hG).zero_mem

/-- **The forms over another configuration** (Core `lem:space-admissible`, `lem:frame-admissible`):
forms `K`, `ψ`, `p` of a second entry with respect to `U` give the forms `K`, `ψ`,
`p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ` with respect to `U'`, for two configurations with values
in `G^c` on the bonds of `X`. -/
theorem IsFormOf.withConfig {G : GaugeGroup N} (hG : G.LieInput) {F : SecondEntryForms N n} {a : ℂ}
    {U U' : Config N n} {X : Finset (Site n)} {J : bondsIn X → Mat} (h : F.IsFormOf G a U X J)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified)
    (hU' : ∀ b ∈ bondsIn X, U' b.1 b.2 ∈ G.complexified) :
    (F.withConfig a U' X J).IsFormOf G a U' X J where
  K_mem := h.K_mem
  K_antisymm := h.K_antisymm
  ψ_mem := h.ψ_mem
  p_mem b hb := by
    have hb' := innerBondsIn_subset_bondsIn X hb
    have hD {V : Config N n} (hV : ∀ b ∈ bondsIn X, V b.1 b.2 ∈ G.complexified) :
        D0 a V F.ψ b.1 b.2 ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hV b hb') (h.ψ_mem _ (mem_bondsIn.1 hb').2))
        (h.ψ_mem _ (mem_bondsIn.1 hb').1))
    rw [h.withConfig_p hb]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (h.p_mem b hb)
      ((G.lieCSubmodule hG).sub_mem (Ds2_mem_of_mem_innerBondsIn hG hU h.K_mem hb)
        (Ds2_mem_of_mem_innerBondsIn hG hU' h.K_mem hb)))
      ((G.lieCSubmodule hG).sub_mem (hD hU) (hD hU'))
  eq b hb := apply_eq_secondEntry_withConfig hb

/-! ### The five numbers -/

section Size

variable {S : Scales} {F : SecondEntryForms N S.size} {G : GaugeGroup N} {U U' : Config N S.size}
  {X T : Finset (Site S.size)} {j : ℕ} {β γ κ : ℝ} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- One term of the change of the remainder: the difference of the transports along a bond, divided
by `a₀`, of a value which is at most `4γ/a_j²`. -/
private theorem norm_smul_Ad_sub_le (h : AreCloseBackgrounds U U' X T (S.L ^ j) κ) (hκ : 0 ≤ κ)
    {b : Bond S.size} (hb : b.site ∈ T) (hX : b.site ∈ X) (hX' : b.plus ∈ X) {Y Y₀ : Mat}
    (h₀ : S.spacing j ^ 2 * ‖Y₀‖ ≤ γ) (hY : ‖Ad (U.val b) Y - Y₀‖ ≤ γ / S.spacing j ^ 2) :
    S.spacing j ^ 3 * ‖(S.spacing 0 : ℂ)⁻¹ • (Ad (U.val b) Y - Y₀) -
      (S.spacing 0 : ℂ)⁻¹ • (Ad (U'.val b) Y - Y₀)‖ ≤ 4 * κ * γ := by
  have hn : 2 < S.size := by linarith [S.four_mul_pow_lt_size (Nat.zero_le S.k), pow_zero S.L]
  have h0 := S.spacing_pos 0
  have hj := S.spacing_pos j
  obtain ⟨h₁, h₂⟩ := h.norm_Ad_val_sub_le (Nat.one_le_pow _ _ S.L_pos) hn hb hX hX' Y
  have h₃ := norm_le_insert' (Ad (U.val b) Y) Y₀
  rw [le_div_iff₀ (by positivity)] at hY
  have h₄ : S.spacing j ^ 2 * ‖Y‖ ≤ 4 * γ := by
    have := mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃ zero_le_two))
      (sq_nonneg (S.spacing j))
    linarith
  have hsp : S.spacing j = S.L ^ j * S.spacing 0 := by
    have h := S.spacing_div_spacing j 0
    rwa [div_eq_iff h0.ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg h0.le]
  calc _ ≤ S.spacing j ^ 3 * ((S.spacing 0)⁻¹ * (κ / ((S.L ^ j : ℕ) : ℝ) * ‖Y‖)) := by gcongr
    _ = κ * (S.spacing j ^ 2 * ‖Y‖) := by
      push_cast
      rw [hsp]
      field_simp
    _ ≤ κ * (4 * γ) := by gcongr
    _ = _ := by ring

/-- **The five numbers of the forms over a close background** (Core, the proofs of
`prop:third-pair`(iv) and of `lem:second-pair-frame`(iii)): forms of a second entry with respect to
`U`, of the size `γ` at the scale `j`, are of the size `(1 + 16κ)γ` with respect to `U'`, with the
remainder of `SecondEntryForms.withConfig`. -/
theorem IsOfSizeOn.withConfig (hs : F.IsOfSizeOn U X T j β γ)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U X J)
    (h : AreCloseBackgrounds U U' X T (S.L ^ j) κ) (hj : j ≤ S.k) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (F.withConfig (S.spacing 0 : ℂ) U' X J).IsOfSizeOn U' X T j β ((1 + 16 * κ) * γ) := by
  have hj₀ := S.spacing_pos j
  have hγ' : γ ≤ (1 + 16 * κ) * γ := by nlinarith [mul_nonneg hκ hγ]
  have hc : γ / S.spacing j ^ 2 + 2 * κ * (γ / S.spacing j ^ 2 + γ / S.spacing j ^ 2) ≤
      (1 + 16 * κ) * γ / S.spacing j ^ 2 := by
    rw [mul_div_assoc]
    have : 0 ≤ κ * (γ / S.spacing j ^ 2) := by positivity
    linarith
  refine ⟨fun x hx μ ν hp ↦ (hs.K_le x hx μ ν hp).trans hγ',
    (HolderBoundOn.of_areCloseBackgrounds h hκ hβ₀ hβ₁ (S.four_mul_pow_lt_size hj)
      (fun i : Fin 4 × Fin 4 ↦ zero_mem_plaqCell i.1 i.2) (by positivity) (fun i x hx hX ↦ ?_)
      hs.K_holder).mono_const hc,
    fun x hx hX ↦ (hs.ψ_le x hx hX).trans hγ',
    (HolderBoundOn.of_areCloseBackgrounds h hκ hβ₀ hβ₁ (S.four_mul_pow_lt_size hj)
      (fun _ ↦ zero_mem_siteCell) (by positivity) (fun _ x hx hX ↦ ?_)
      hs.ψ_holder).mono_const hc, fun b hb hbT ↦ ?_⟩
  · rw [le_div_iff₀' (by positivity)]
    exact hs.K_le x hx _ _ (plaqCorners_subset_of_plaqCell hX)
  · rw [le_div_iff₀' (by positivity)]
    exact hs.ψ_le x hx (by simpa only [ofs_zero] using hX 0 zero_mem_siteCell)
  · have hb' := innerBondsIn_subset_bondsIn X hb
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb'
    -- the three terms of `(D^*_U - D^*_{U'})K` and the one of `(D_U - D_{U'})ψ`
    have hK (ν : Fin 4) (hν : ν ≠ b.1) :
        S.spacing j ^ 3 * ‖Dbw (S.spacing 0 : ℂ) U ν (F.K ν b.1) b.2 -
          Dbw (S.spacing 0 : ℂ) U' ν (F.K ν b.1) b.2‖ ≤ 4 * κ * γ := by
      obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
      exact norm_smul_Ad_sub_le h hκ (b := ⟨b.2, ν, false⟩) hbT hx
        (h₂ (mem_plaqCorners_self _ _ _)) (hs.K_le b.2 hbT ν b.1 h₁)
        (hs.norm_Ad_val_K_sub_le hβ₀ hb hbT hν)
    have hψ : S.spacing j ^ 3 * ‖D0 (S.spacing 0 : ℂ) U F.ψ b.1 b.2 -
        D0 (S.spacing 0 : ℂ) U' F.ψ b.1 b.2‖ ≤ 4 * κ * γ :=
      norm_smul_Ad_sub_le h hκ (b := ⟨b.2, b.1, true⟩) hbT hx hx' (hs.ψ_le b.2 hbT hx)
        (hs.norm_Ad_val_ψ_sub_le hβ₀ hb' hbT)
    have hDs : S.spacing j ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U F.K b.1 b.2 -
        Ds2 (S.spacing 0 : ℂ) U' F.K b.1 b.2‖ ≤ 12 * κ * γ := by
      have e : Ds2 (S.spacing 0 : ℂ) U F.K b.1 b.2 - Ds2 (S.spacing 0 : ℂ) U' F.K b.1 b.2 =
          ∑ ν ∈ univ.erase b.1, (Dbw (S.spacing 0 : ℂ) U ν (F.K ν b.1) b.2 -
            Dbw (S.spacing 0 : ℂ) U' ν (F.K ν b.1) b.2) := by
        simp only [Ds2, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.filter_ne']
      rw [e, ← le_div_iff₀' (by positivity)]
      refine (norm_sum_le_of_le _ fun ν hν ↦ (le_div_iff₀' (by positivity)).2
        (hK ν (ne_of_mem_erase hν))).trans_eq ?_
      rw [Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    rw [hF.withConfig_p hb]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) (by positivity)).trans ?_
    rw [mul_add, mul_add]
    linarith [hs.p_le b hb hbT]

end Size

/-! ### The units of the sites -/

section UnitSize

variable [NeZero N] {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {F : SecondEntryForms N S.size} {G : GaugeGroup N} {U U' : Config N S.size}
  {X : Finset (Site S.size)} {c : Form1 N S.size} {β γ ρ : ℝ}
  {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- A gauge field `U` and `U' = e^{ia₀c}U` are close backgrounds from a site `x` at the scale
`j(x)`, if `a(x)‖c‖ ≤ ρ` at the bonds within the distance `a(x)` of `x`. -/
theorem areCloseBackgrounds_sc (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (S.spacing 0 : ℂ) c U)) {x : Site S.size}
    (hc : ∀ b ∈ bondsIn X, d1 x b.2 ≤ S.L ^ D.toDomSeq.sc x →
      D.spacingAt x * ‖c b.1 b.2‖ ≤ ρ) :
    AreCloseBackgrounds U U' X {x} (S.L ^ D.toDomSeq.sc x) (12 * ρ) := by
  refine areCloseBackgrounds_of_eqOnBondsIn_expMul (Nat.one_le_pow _ _ S.L_pos)
    (S.spacing_pos 0).le hρ₀ hρ hU hU' fun y hy b hb hd ↦ ?_
  obtain rfl := mem_singleton.1 hy
  refine (Eq.trans_le ?_ (hc b hb hd))
  have h := S.spacing_div_spacing (D.toDomSeq.sc y) 0
  rw [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
  rw [DomainSeq.spacingAt, h]
  push_cast
  ring

/-- Two gauge fields `U` and `U' = e^{ia₀c}U`, with a form `c` with values in `𝔤`, are close
backgrounds from a site `x` at the scale `j(x)`, if `a(x)‖c‖ ≤ ρ` at the bonds within the distance
`a(x)` of `x`.  In contrast to `areCloseBackgrounds_sc`, `ρ` need not be small. -/
theorem areCloseBackgrounds_sc_of_mem_lie (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (S.spacing 0 : ℂ) c U))
    (hcm : ∀ b ∈ bondsIn X, c b.1 b.2 ∈ G.lie) {x : Site S.size}
    (hc : ∀ b ∈ bondsIn X, d1 x b.2 ≤ S.L ^ D.toDomSeq.sc x →
      D.spacingAt x * ‖c b.1 b.2‖ ≤ ρ) :
    AreCloseBackgrounds U U' X {x} (S.L ^ D.toDomSeq.sc x) (2 * ρ) := by
  have h₀ := S.spacing_pos 0
  refine areCloseBackgrounds_of_norm_sub_le (Nat.one_le_pow _ _ S.L_pos) hU (fun b hb ↦ ?_)
    fun y hy b hb hd ↦ ?_
  · rw [hU' b hb]
    exact G.carrier.mul_mem ((hcm b hb).2 (S.spacing 0)) (hU b hb)
  · obtain rfl := mem_singleton.1 hy
    refine le_trans ?_ (hc b hb hd)
    have hZ : IsSelfAdjoint ((S.spacing 0 : ℂ) • c b.1 b.2) :=
      IsSelfAdjoint.smul (Complex.conj_ofReal (S.spacing 0)) (hcm b hb).1
    have h := norm_expU_I_smul_sub_one_le hZ
    rw [smul_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le] at h
    have e : (U' b.1 b.2 : Mat) - U b.1 b.2 =
        ((expU ((Complex.I * (S.spacing 0 : ℂ)) • c b.1 b.2) : Mat) - 1) * U b.1 b.2 := by
      rw [hU' b hb, expMul, Units.val_mul, sub_mul, one_mul]
    have hs := S.spacing_div_spacing (D.toDomSeq.sc y) 0
    rw [div_eq_iff h₀.ne', Nat.cast_zero, sub_zero, zpow_natCast] at hs
    rw [e, DomainSeq.spacingAt, hs, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (((norm_mul_le _ _).trans (mul_le_of_le_one_right
      (norm_nonneg _) (IsU.norm_le_one (G.unitary _ (hU b hb))))).trans h) (by positivity)

omit [NeZero N] in
/-- **The change of the background in the five numbers**, for backgrounds which are close at every
site of `X`, in the unit of the site (Core, the proof of `prop:third-pair`(iv)): numbers `γ` over
`U` give `(1 + 16κ)γ` over `U'`.  Two gauge fields are close by
`areCloseBackgrounds_of_norm_sub_le`. -/
theorem IsOfUnitSizeOn.withConfig_of_areCloseBackgrounds {κ : ℝ}
    (hs : F.IsOfUnitSizeOn D U X β γ) (hF : F.IsFormOf G (S.spacing 0 : ℂ) U X J)
    (h : ∀ x ∈ X, AreCloseBackgrounds U U' X {x} (S.L ^ D.toDomSeq.sc x) κ)
    (hκ : 0 ≤ κ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (F.withConfig (S.spacing 0 : ℂ) U' X J).IsOfUnitSizeOn D U' X β ((1 + 16 * κ) * γ) :=
  fun x hx ↦
    have hγ : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ _).trans
      ((hs x hx).ψ_le x (mem_singleton_self x) hx)
    (hs x hx).withConfig hF (h x hx) (D.toDomSeq.sc_le x) hκ hγ hβ₀ hβ₁

/-- **The change of the background in the five numbers**, from a gauge field to a move of it (Core,
the proof of `prop:third-pair`(iv)): forms of a second entry over the gauge field `U`, with the
numbers `γ` in the units of the sites, are with the remainder of `SecondEntryForms.withConfig` of
the size `(1 + 192ρ)γ` over `U' = e^{ia₀c}U`, if `a(x)‖c‖ ≤ ρ ≤ 1/32` within the distance `a(x)` of
every site `x` of `X`.  They are forms over `U'` by `SecondEntryForms.IsFormOf.withConfig`. -/
theorem IsOfUnitSizeOn.withConfig (hs : F.IsOfUnitSizeOn D U X β γ)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U X J) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (S.spacing 0 : ℂ) c U))
    (hc : ∀ x ∈ X, ∀ b ∈ bondsIn X, d1 x b.2 ≤ S.L ^ D.toDomSeq.sc x →
      D.spacingAt x * ‖c b.1 b.2‖ ≤ ρ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (F.withConfig (S.spacing 0 : ℂ) U' X J).IsOfUnitSizeOn D U' X β ((1 + 192 * ρ) * γ) :=
  (hs.withConfig_of_areCloseBackgrounds hF
    (fun x hx ↦ areCloseBackgrounds_sc hρ₀ hρ hU hU' (hc x hx)) (by positivity) hβ₀ hβ₁).mono_const
      (by linarith)

/-- **The change of the background in the five numbers**, from a move of a gauge field to the gauge
field (Core, the proofs of `prop:third-pair`(iv) and `lem:frame-admissible`): the other direction of
`SecondEntryForms.IsOfUnitSizeOn.withConfig`, with the same constant. -/
theorem IsOfUnitSizeOn.withConfig_symm (hs : F.IsOfUnitSizeOn D U' X β γ)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U' X J) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (S.spacing 0 : ℂ) c U))
    (hc : ∀ x ∈ X, ∀ b ∈ bondsIn X, d1 x b.2 ≤ S.L ^ D.toDomSeq.sc x →
      D.spacingAt x * ‖c b.1 b.2‖ ≤ ρ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (F.withConfig (S.spacing 0 : ℂ) U X J).IsOfUnitSizeOn D U X β ((1 + 192 * ρ) * γ) :=
  (hs.withConfig_of_areCloseBackgrounds hF
    (fun x hx ↦ (areCloseBackgrounds_sc hρ₀ hρ hU hU' (hc x hx)).symm) (by positivity) hβ₀
      hβ₁).mono_const (by linarith)

/-- **The change of the background in the five numbers**, between two gauge fields `U` and
`U' = e^{ia₀c}U` with a form `c` with values in `𝔤` (Core, the proof of
`lem:second-pair-frame`(iii), "since `a_h‖θ_♭A‖ ≤ 1`"): forms over `U'` with the numbers `γ` have
the numbers `(1 + 32ρ)γ` over `U`, if `a(x)‖c‖ ≤ ρ` within the distance `a(x)` of every site `x` of
`X`.  In contrast to `SecondEntryForms.IsOfUnitSizeOn.withConfig_symm`, `ρ` need not be small. -/
theorem IsOfUnitSizeOn.withConfig_symm_of_mem_lie (hs : F.IsOfUnitSizeOn D U' X β γ)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U' X J) (hρ₀ : 0 ≤ ρ)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hU' : EqOnBondsIn X U' (expMul (S.spacing 0 : ℂ) c U))
    (hcm : ∀ b ∈ bondsIn X, c b.1 b.2 ∈ G.lie)
    (hc : ∀ x ∈ X, ∀ b ∈ bondsIn X, d1 x b.2 ≤ S.L ^ D.toDomSeq.sc x →
      D.spacingAt x * ‖c b.1 b.2‖ ≤ ρ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (F.withConfig (S.spacing 0 : ℂ) U X J).IsOfUnitSizeOn D U X β ((1 + 32 * ρ) * γ) :=
  (hs.withConfig_of_areCloseBackgrounds hF
    (fun x hx ↦ (areCloseBackgrounds_sc_of_mem_lie hU hU' hcm (hc x hx)).symm) (by positivity) hβ₀
      hβ₁).mono_const (by linarith)

end UnitSize

end SecondEntryForms

/-! ### The norms of a form -/

section Norms

variable [NeZero N] {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {A c : Form1 N S.size}
  {x z : Site S.size} {a τ m : ℝ}

/-- **The norm `N(c; x)` for the two backgrounds** `U` and `e^{ia₀A}U`: they differ by at most
`8τ` times the one for the gauge field `U`, if `a‖A(x)‖ ≤ τ ≤ 1/32`. -/
theorem abs_unitNorm_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hτ : τ ≤ 1 / 32)
    (hA : ∀ μ, a * ‖A μ x‖ ≤ τ) :
    |unitNorm (expMul (S.spacing 0 : ℂ) A U) c a x - unitNorm U c a x| ≤
      8 * τ * unitNorm U c a x := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ a * ‖A 0 x‖).trans (hA 0)
  have hN : 0 ≤ unitNorm U c a x := unitNorm_nonneg ha'.le
  unfold unitNorm at hN ⊢
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (sq_nonneg a)).trans ?_
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨μ, ν⟩ ↦ ?_
  have hc' := mul_norm_add_unit_le (c := c) (x := x) hU ha μ ν
  have hE := efun_bound h₀ (Z := A μ x) (((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    (hA μ)).trans hτ) (Ad (U μ x) (c ν (x + unit _ μ)))
  rw [G.opNorm_Ad (hU μ x)] at hE
  rw [Pi.sub_apply, gradU_expMul, add_sub_cancel_left, le_div_iff₀' (by positivity)]
  calc _ ≤ a ^ 2 * (8 * ‖A μ x‖ * ‖c ν (x + unit _ μ)‖) := by gcongr
    _ = 8 * (a * ‖A μ x‖) * (a * ‖c ν (x + unit _ μ)‖) := by ring
    _ ≤ 8 * τ * unitNorm U c a x := by gcongr; exact hA μ

/-- **The norm for the move is at most `(1 + 8τ)` times that for the gauge field.** -/
theorem unitNorm_expMul_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hτ : τ ≤ 1 / 32)
    (hA : ∀ μ, a * ‖A μ x‖ ≤ τ) :
    unitNorm (expMul (S.spacing 0 : ℂ) A U) c a x ≤ (1 + 8 * τ) * unitNorm U c a x := by
  linarith [(abs_le.1 (abs_unitNorm_expMul_sub_le (c := c) hU ha hτ hA)).2]

/-- **The norm for the gauge field is at most `(1 + 16τ)` times that for the move.** -/
theorem unitNorm_le_expMul (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hτ : τ ≤ 1 / 32)
    (hA : ∀ μ, a * ‖A μ x‖ ≤ τ) :
    unitNorm U c a x ≤ (1 + 16 * τ) * unitNorm (expMul (S.spacing 0 : ℂ) A U) c a x := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ a * ‖A 0 x‖).trans (hA 0)
  have hN : 0 ≤ unitNorm U c a x := unitNorm_nonneg ha'.le
  have h := (abs_le.1 (abs_unitNorm_expMul_sub_le (c := c) hU ha hτ hA)).1
  -- `1 ≤ (1 + 16τ)(1 - 8τ)` for `τ ≤ 1/16`
  have h₁ := mul_le_mul_of_nonneg_left (by linarith :
    (1 - 8 * τ) * unitNorm U c a x ≤ unitNorm (expMul (S.spacing 0 : ℂ) A U) c a x)
    (by positivity : 0 ≤ 1 + 16 * τ)
  have h₂ : 0 ≤ τ * (1 - 16 * τ) * unitNorm U c a x :=
    mul_nonneg (mul_nonneg hτ₀ (by linarith)) hN
  linarith

/-- **The increments of the first differences for the two backgrounds** `U` and `e^{ia₀A}U`, each
with its own transports, along a shortest path of at most `a / a₀` bonds: `a²` times their
difference is at most `47τm (|z - x|₁ a₀ / a)`, if `N(A; p) ≤ τ ≤ 1/32` and `N(c; p) ≤ m`, both
with respect to the gauge field `U`, at the sites `p` which are not farther from `x` than `z`
(the bounds with respect to `e^{ia₀A}U` give these by `unitNorm_le_expMul`). -/
theorem sq_mul_abs_gradIncrement_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hd : S.spacing 0 * d1 x z ≤ a) (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ)
    (hc : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) :
    a ^ 2 * |gradIncrement (expMul (S.spacing 0 : ℂ) A U) c x z γ - gradIncrement U c x z γ| ≤
      47 * τ * m * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA x hx)
  have hm : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc x hx)
  rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
  · rw [gradIncrement_of_d1_eq_zero hγ h0, gradIncrement_of_d1_eq_zero hγ h0]
    simp [h0]
  have h0' : (0 : ℝ) < d1 x z := by exact_mod_cast h0
  set W := expMul (S.spacing 0 : ℂ) A U with hW
  set δ : ℝ := S.spacing 0 * d1 x z / a with hδ
  have hδ₀ : 0 ≤ δ := by positivity
  have hδ₁ : δ ≤ 1 := (div_le_one ha').2 hd
  -- the transports along the path are close
  have hclose : AreCloseBackgrounds U W univ {x} (d1 x z) (12 * (δ * τ)) := by
    refine areCloseBackgrounds_of_eqOnBondsIn_expMul (G := G) h0 h₀.le (by positivity)
      ((mul_le_of_le_one_left hτ₀ hδ₁).trans hτ) (fun b _ ↦ hU _ _) (fun _ _ ↦ rfl)
      fun y hy b _ hb ↦ ?_
    obtain rfl := mem_singleton.1 hy
    calc (d1 y z : ℝ) * (S.spacing 0 * ‖A b.1 b.2‖) = δ * (a * ‖A b.1 b.2‖) := by
          rw [hδ]; field_simp
      _ ≤ δ * τ := by
          gcongr
          exact (mul_norm_le_unitNorm (U := U) ha'.le b.1).trans (hA _ hb)
  rw [← le_div_iff₀' (by positivity)]
  refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i ↦ ?_)
  rw [le_div_iff₀' (by positivity)]
  have h₁ := sq_mul_norm_transport_gradU_expMul_sub_sub_le hU ha hτ hγ hA hc i
  rw [← hW, ← hδ] at h₁
  have h₂ := (hclose x (mem_singleton_self x) z γ hγ le_rfl
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) (gradU (S.spacing 0 : ℂ) W c i z)).1
  rw [div_self h0'.ne', mul_one, norm_sub_rev] at h₂
  have h₃ : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) W c i z‖ ≤ 5 / 4 * m :=
    (sq_mul_norm_gradU_expMul_le hU ha hτ (hA z le_rfl) (hc z le_rfl) i).trans (by gcongr; linarith)
  have e : ((fun i ↦ Ad (W.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) -
        gradU (S.spacing 0 : ℂ) W c i x) - fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) -
          gradU (S.spacing 0 : ℂ) U c i x) i =
      (Ad (W.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) -
        Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) W c i z)) +
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) - gradU (S.spacing 0 : ℂ) W c i x -
        (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x)) := by
    rw [Pi.sub_apply]
    abel
  rw [e]
  calc _ ≤ a ^ 2 * (12 * (δ * τ) * ‖gradU (S.spacing 0 : ℂ) W c i z‖) + 32 * τ * m * δ := by
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg a)).trans ?_
        rw [mul_add]
        gcongr
    _ = 12 * (δ * τ) * (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) W c i z‖) + 32 * τ * m * δ := by ring
    _ ≤ 12 * (δ * τ) * (5 / 4 * m) + 32 * τ * m * δ := by gcongr
    _ = _ := by ring

end Norms

end CoreLean.WilsonLoop
