module

public import CoreLean.WilsonLoop.Core.NearTermAffine

/-!
# The energy of a cell as a sum of second derivatives

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The quadratic part": the energy `𝔈_□(F̂)` of `lem:cell-energy` at a real curvature is the sum over the points of the cell and over the domains of the second derivatives of the terms at the affine field `L^{F̂}`. The sum is a quadratic form in `F̂`, so that its value at a complex curvature is a combination of four energies at real ones.

* `constCurvatureForm_step`, `hessLin_constCurvatureForm`: the differences of the affine field on a box about its centre.
* `isNearSize_constCurvatureForm_of_box`: its size on a box.
* `RegularFamily.affineForm`: the second derivative of a term at the affine field; `affineForm_complex`: its value at a complex curvature.
* `RegularFamily.IsRegular.cellEnergy_eq_sum_affineForm`: the energy at a real curvature.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ComplexStarModule Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Box

variable {n : ℕ} [NeZero n] {a : ℝ} {x₀ x : Site n} {R : ℕ} {K : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ}

theorem natAbs_crdAt_le_of_dinf (hx : dinf x x₀ ≤ R) (κ : Fin 4) : (crdAt x₀ x κ).natAbs ≤ R := (cd_le_dinf x x₀ κ).trans hx

theorem crdAt_add_unit (hx : dinf x x₀ ≤ R) (hR : 2 * (R + 1) < n) (κ : Fin 4) : crdAt x₀ (x + unit n κ) = crdAt x₀ x + Pi.single κ 1 := by
  funext ν
  have h1 := natAbs_crdAt_le_of_dinf hx ν
  have e : (x + unit n κ) ν - x₀ ν = (x ν - x₀ ν) + (((Pi.single κ 1 : Fin 4 → ℤ) ν : ℤ) : ZMod n) := by
    have h0 := congrFun (intCast_single (n := n) κ) ν
    rw [Pi.add_apply, ← h0]
    abel
  have h2 : |(Pi.single κ 1 : Fin 4 → ℤ) ν| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  unfold crdAt at h1 ⊢
  rw [e, valMinAbs_add_intCast]
  · rfl
  · have h3 := abs_add_le (x ν - x₀ ν).valMinAbs ((Pi.single κ 1 : Fin 4 → ℤ) ν)
    rw [Int.abs_eq_natAbs (x ν - x₀ ν).valMinAbs] at h3
    omega

/-- **The first differences of the affine field are constant** on a box about its centre. -/
theorem constCurvatureForm_step (hx : dinf x x₀ ≤ R) (hR : 2 * (R + 1) < n) (κ ν : Fin 4) : constCurvatureForm a x₀ K ν (x + unit n κ) - constCurvatureForm a x₀ K ν x = (a : ℂ) • (2 : ℂ)⁻¹ • K κ ν := by
  rw [constCurvatureForm_eq_linExp, constCurvatureForm_eq_linExp, linExp, linExp, ← sum_sub_distrib]
  rw [sum_eq_single κ]
  · rw [← sub_smul, crdAt_add_unit hx hR, Pi.add_apply, Pi.single_eq_same]
    congr 1
    push_cast
    ring
  · intro ρ _ hρ
    rw [crdAt_add_unit hx hR, Pi.add_apply, Pi.single_eq_of_ne hρ, add_zero, sub_self]
  · exact fun h ↦ (h (mem_univ κ)).elim

theorem dinf_sub_unit_le (hx : dinf x x₀ ≤ R) (ν : Fin 4) : dinf (x - unit n ν) x₀ ≤ R + 1 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4, ν ≠ μ := ⟨ν + 1, by simp⟩
  have h1 := dinf_le_one_of_mem_plaqCorners (x := x - unit n ν) hμ (mem_plaqCorners_self _ ν μ) (w := x) (by simp [plaqCorners])
  have h2 := dinf_triangle (x - unit n ν) x x₀
  omega

/-- **The divergence of the curvature of the affine field vanishes** on a box about its centre. -/
theorem hessLin_constCurvatureForm [NeZero N] (hG : G.LieInput) (ha : (a : ℂ) ≠ 0) (hx : dinf x x₀ ≤ R) (hR : 2 * (R + 2) < n) (μ : Fin 4) : hessLin (a : ℂ) hG ha 1 (constCurvatureForm a x₀ K) μ x = 0 := by
  refine hessLin_oneC_eq_zero hG ha fun ν ↦ ?_
  have h : ∀ y, dinf y x₀ ≤ R + 1 → D1 (a : ℂ) RelativeAverage.oneC (constCurvatureForm a x₀ K) ν μ y = (a : ℂ)⁻¹ • ((a : ℂ) • (2 : ℂ)⁻¹ • K ν μ) - (a : ℂ)⁻¹ • ((a : ℂ) • (2 : ℂ)⁻¹ • K μ ν) := fun y hy ↦ by
    have e : ∀ (κ : Fin 4) (l : Form0 N n), Dfw (a : ℂ) (1 : Config N n) κ l y = (a : ℂ)⁻¹ • (l (y + unit n κ) - l y) := fun κ l ↦ D0_trivial_apply (a : ℂ) l κ y
    change Dfw (a : ℂ) (1 : Config N n) ν (constCurvatureForm a x₀ K μ) y - Dfw (a : ℂ) (1 : Config N n) μ (constCurvatureForm a x₀ K ν) y = _
    rw [e, e, constCurvatureForm_step hy (by omega), constCurvatureForm_step hy (by omega)]
  rw [h _ (dinf_sub_unit_le hx ν), h _ (hx.trans (Nat.le_succ R))]

/-- The bound of the affine field on a box about its centre. -/
theorem norm_constCurvatureForm_le (ha : 0 < a) {k : ℝ} {ν : Fin 4} (hK : ∀ κ, ‖K κ ν‖ ≤ k) (hx : dinf x x₀ ≤ R) : ‖constCurvatureForm a x₀ K ν x‖ ≤ 2 * a * R * k := by
  rw [constCurvatureForm_eq_linExp, linExp]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ a * R * k / 2) fun κ _ ↦ ?_).trans_eq ?_)
  · have h1 : |(crdAt x₀ x κ : ℝ)| ≤ R := by
      have := natAbs_crdAt_le_of_dinf hx κ
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    calc a * |(crdAt x₀ x κ : ℝ)| * (2⁻¹ * ‖K κ ν‖) ≤ a * R * (2⁻¹ * k) := mul_le_mul (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left (hK κ) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end Box

/-- **The size of the affine field on a box** about its centre: `R'` bounds the distances from the centre for the size, `R` those for the coordinates. -/
theorem isNearSize_constCurvatureForm_of_box {S : Scales} {X : Finset (Site S.size)} {j R R' : ℕ} {x₀ : Site S.size} {K : Fin 4 → Fin 4 → Mat} {k r : ℝ} (hG : G.LieInput) (hKm : ∀ κ ν, K κ ν ∈ G.lieC) (hK : ∀ κ ν, S.spacing j ^ 2 * ‖K κ ν‖ ≤ k) (hX : ∀ x ∈ X, dinf x x₀ ≤ R) (hR : 2 * (R + 1) < S.size)
    (hX' : ∀ x ∈ X, dinf x x₀ ≤ R') (hr : 1 ≤ r) (hR' : (R' : ℝ) ≤ r * S.L ^ j) (β : ℝ) : IsNearSize G S X j β (2 * r * k) (constCurvatureForm (S.spacing 0) x₀ K, 0) := by
  have h0 := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hLj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  have k0 : 0 ≤ k := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (hK 0 0)
  have r0 : 0 ≤ r := zero_le_one.trans hr
  have hK' : ∀ κ ν, ‖K κ ν‖ ≤ k / S.spacing j ^ 2 := fun κ ν ↦ (le_div_iff₀' (by positivity)).2 (hK κ ν)
  refine ⟨fun ν x ↦ ?_, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, isFieldOfSize_one_of_lattice (fun b hb ↦ ?_) fun κ ν x hx ↦ ?_, 0, SecondEntryForms.isFormOf_zero _ _ _ _, SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _ (by positivity)⟩
  · change constCurvatureForm (S.spacing 0) x₀ K ν x ∈ G.lieC
    rw [constCurvatureForm_eq_linExp]
    exact linExp_crdAt_mem hG (fun κ ↦ (G.lieCSubmodule hG).smul_mem _ (hKm κ ν)) x
  · change S.spacing 0 * ‖constCurvatureForm (S.spacing 0) x₀ K b.1 b.2‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_constCurvatureForm_le h0 (fun κ ↦ hK' κ b.1) (hX' _ (mem_bondsIn.1 hb).1)) h0.le).trans ?_
    calc _ = 2 * R' * (S.spacing 0 ^ 2 * (k / S.spacing j ^ 2)) := by ring
      _ ≤ 2 * (r * S.L ^ j) * (S.spacing 0 ^ 2 * (k / S.spacing j ^ 2)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' (by norm_num)) (by positivity)
      _ = _ := by rw [hLj]; field_simp
  · change S.spacing 0 * ‖(constCurvatureForm (S.spacing 0) x₀ K ν (x + unit S.size κ) - constCurvatureForm (S.spacing 0) x₀ K ν x : Mat)‖ ≤ _
    rw [constCurvatureForm_step (hX x (plaqCorners_subset_iff.1 hx).1) hR, norm_ofReal_smul_mat h0.le, norm_smul, norm_inv, Complex.norm_ofNat]
    calc _ ≤ S.spacing 0 * (S.spacing 0 * (2⁻¹ * (k / S.spacing j ^ 2))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK' κ ν) (by norm_num)) h0.le) h0.le
      _ = 2⁻¹ * k / ((S.L : ℝ) ^ j) ^ 2 := by rw [hLj]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hr k0, k0]) (by positivity)

namespace RegularFamily

variable {n : ℕ} [NeZero n] {π c : CubeGrid n}

/-- **The second derivative of a term at the affine field** `L^{F̂}` about `x₀` (Core, the proof of `lem:cell-smooth`: `H_{X,z}[L^{F̂}, L^{F̂}]`). -/
def affineForm (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) (x₀ : Site n) (K : Fin 4 → Fin 4 → Mat) (X : Finset π.Idx) (z : c.Idx) : ℂ :=
  fderiv ℂ (fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG (constCurvatureForm a x₀ K, 0)) (toNearForms hG (constCurvatureForm a x₀ K, 0))

/-- **The value at a complex curvature** `F₁ + iF₂` is a combination of the values at `F₁`, `F₂`, `F₁ + F₂`, and `F₁ - F₂`. -/
theorem affineForm_complex (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) (x₀ : Site n) (K₁ K₂ : Fin 4 → Fin 4 → Mat) (X : Finset π.Idx) (z : c.Idx) :
    E.affineForm hG a x₀ (K₁ + Complex.I • K₂) X z = E.affineForm hG a x₀ K₁ X z - E.affineForm hG a x₀ K₂ X z + Complex.I / 2 * (E.affineForm hG a x₀ (K₁ + K₂) X z - E.affineForm hG a x₀ (K₁ - K₂) X z) := by
  unfold affineForm
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℂ (fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z)) 0 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin 4 → Fin 4 → Mat) → NearForms n hG, ℓ = fun K ↦ toNearForms hG (constCurvatureForm a x₀ K, 0) := ⟨_, rfl⟩
  have hadd : ∀ K K', ℓ (K + K') = ℓ K + ℓ K' := fun K K' ↦ by
    have e : ((constCurvatureForm a x₀ (K + K'), 0) : Form1 N n × Form1 N n) = (constCurvatureForm a x₀ K, 0) + (constCurvatureForm a x₀ K', 0) := by rw [map_add, Prod.mk_add_mk, add_zero]
    rw [hℓ]
    dsimp only
    rw [e, map_add]
  have hsmul : ∀ (w : ℂ) K, ℓ (w • K) = w • ℓ K := fun w K ↦ by
    have e : ((constCurvatureForm a x₀ (w • K), 0) : Form1 N n × Form1 N n) = w • (constCurvatureForm a x₀ K, 0) := by rw [map_smul, Prod.smul_mk, smul_zero]
    rw [hℓ]
    dsimp only
    rw [e, map_smul]
  have hsub : ∀ K K', ℓ (K - K') = ℓ K - ℓ K' := fun K K' ↦ eq_sub_of_add_eq (by rw [← hadd, sub_add_cancel])
  have h : ∀ K, toNearForms hG (constCurvatureForm a x₀ K, 0) = ℓ K := fun K ↦ by rw [hℓ]
  simp only [h, ← hT]
  simp only [hadd, hsub, hsmul, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination (T (ℓ K₂) (ℓ K₂)) * Complex.I_mul_I

/-- **The energy of a cell at a real curvature is the sum of the second derivatives of the terms** (Core, the proof of `lem:cell-smooth`, "The quadratic part"). -/
theorem IsRegular.cellEnergy_eq_sum_affineForm [NeZero N] [CompactSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) {S : Scales} {π c : CubeGrid S.size} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₁ κ β : ℝ} (hE : (E.subAction β).IsRegular G 𝔘 E₁ κ) (hs : c.side ≤ π.side) (h32 : 32 * π.side ≤ S.size)
    (hnear : ∀ X, ∀ᶠ v in 𝓝 (0 : NearForms S.size hG), nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v ∈ 𝔘 X) {b : π.Idx} {x₀ : Site S.size} (hx₀ : x₀ ∈ π.sites b) {K : Fin 4 → Fin 4 → Mat} (hK : ∀ κ ν, K κ ν ∈ G.lie) :
    E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b) x₀ K = ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4), (E.subAction β).affineForm hG (S.spacing 0) x₀ K X z := by
  have hs1 := π.side_pos
  have ha' : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (S.spacing_pos 0).ne'
  have hbox : ∀ {x}, x ∈ siteBox (π.centre b) (S.size / 4) → dinf x x₀ ≤ S.size / 4 + π.side := fun {x} hx ↦ by
    have h1 := mem_siteBox.1 hx
    have h2 := mem_siteBox.1 (CubeGrid.sites_subset_siteBox b hx₀)
    have h3 := dinf_triangle x (π.centre b) x₀
    rw [dinf_comm (π.centre b) x₀] at h3
    omega
  have hterm : ∀ (z : c.Idx) (X : Finset π.Idx), X ∈ (Cubes.domains π.num).filter (fun X ↦ z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4)) → ContDiffAt ℝ 2 (fun s : ℝ ↦ (E.subAction β) X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) z) 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ (E.subAction β) X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) z) 0 = (E.subAction β).affineForm hG (S.spacing 0) x₀ K X z := fun z X hX ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
    exact hE.iteratedDeriv_ofCurrent_eq_secondForm h1 h2 hsimple (hnear X) ha' (fun μ x ↦ G.lie_subset_lieC (constCurvatureForm_mem_lie hG hK μ x)) fun d hd ↦ hessLin_constCurvatureForm hG ha' (hbox (h3 (mem_bondsIn.1 hd).1)) (by omega) d.1
  unfold cellEnergy
  have e : (fun s : ℝ ↦ E.cellSum (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) = fun s : ℝ ↦ ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4), (E.subAction β) X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) z :=
    funext fun s ↦ E.cellSum_siteBox_eq_sum_sumIn hs (by omega) (S.spacing 0) hG β b _
  rw [e, (iteratedDeriv_two_sum _ fun z _ ↦ (iteratedDeriv_two_sum _ fun X hX ↦ (hterm z X hX).1).1).2]
  exact sum_congr rfl fun z _ ↦ (iteratedDeriv_two_sum _ fun X hX ↦ (hterm z X hX).1).2.trans (sum_congr rfl fun X hX ↦ (hterm z X hX).2)

end RegularFamily

end CoreLean.WilsonLoop

end
