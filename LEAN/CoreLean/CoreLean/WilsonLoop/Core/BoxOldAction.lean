module

public import CoreLean.WilsonLoop.Core.BoxLandauGauge
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction

/-!
# The action of the background of the box in the old region

Step (1) of the proof of `prop:wilson-terms` in the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  The background `U^r_0` of the box is, up to a gauge
transformation, `e^{ia₀𝔸_0}` in the box, with `a_n‖𝔸_0‖, a_n²‖∇𝔸_0‖ ≤ b` on `Z''_n`
(`prop:box-background`(iv), `CubeTestParams.BoxLandauProperty`, `b = C₁₄ M⁷ ε / 5`).  So its
plaquettes there are at most `10 b (a₀/a_n)²`.  The weight `ζ₁` is supported in `Z''_{h+1}`, which
lies in a cube of side `100 M R_{h+1} a_{h+1}`, `h = n - N`, and

`0 ≤ A(ζ₁, U^r_0) ≤ 300 (100 L M R_{h+1})⁴ (b L^{-2N})²`.

Divided by `g_n²` this is at most the second number of `η_W`.

## Main statements

* `CoreLean.WilsonLoop.re_plaquetteActionOn_eq_sum`: the weighted action of a gauge field on a
  support is `Σ_p ζ(p) |U(∂p) - 1|² / 2`.
* `CoreLean.WilsonLoop.CubeTestParams.BoxLandauProperty.plaqDev_le`: the plaquettes of a field with
  the Landau gauge of `prop:box-background`(iv).
* `CoreLean.WilsonLoop.Label.IsSmallOld.inCube_reducedRegion_oldOrder_add_one`: `Z''_{h+1}` lies in
  a cube of side `100 M R_{h+1} a_{h+1}`.
* `CoreLean.WilsonLoop.CubeTestParams.BoxLandauProperty.re_plaquetteActionOn_mem_Icc`: the
  bound of `A(ζ₁, U^r_0)`.

## Implementation notes

* The Core has the side `106 M R_{h+1} a_{h+1}`; `Z''_{h+1} = W_h^{∼3} ⊂ X ∩ Z_{h+1}`, which lies in
  a cube of side `100 M R_{h+1} a_{h+1}` by `eq:old-component`.
* The field is any continuation of `U^r_0`; only the plaquettes with corners in the box count.

## References

* Core, `prop:wilson-terms` (step (1)), `prop:box-background`(iv), `cor:moved-plaquette`,
  `lem:action`(i), `def:treated-components`(ii), `lem:reduced-regions`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The weighted action of a gauge field on a support** (Core, `lem:action`(i)):
`A_{W,ζ}(U) = Σ_{p ⊆ W} ζ(p) |U(∂p) - 1|² / 2`. -/
theorem re_plaquetteActionOn_eq_sum {m : ℕ} [NeZero m] (W : Finset (Site m))
    (ζ : Site m × Fin 4 × Fin 4 → ℝ) (U : GField G m) :
    (plaquetteActionOn W ζ U.toConfig).re =
      ∑ p ∈ plaquettesIn W, ζ p * ((plaqDev U p : ℝ) ^ 2 / 2) := by
  rw [← re_plaquetteAction_ite_eq_sum ζ fun p hp ↦ (mem_plaquettesIn.1 hp).1,
    plaquetteActionOn_eq_plaquetteAction_ite]
  refine congrArg Complex.re (sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦
    sum_congr rfl fun ν _ ↦ ?_)
  by_cases h : μ < ν <;> simp [h, mem_plaquettesIn]

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **`Z''_{h+1}` lies in a cube of side `100 M R_{h+1} a_{h+1}`** (Core, `prop:wilson-terms`, step
(1)): `Z''_{h+1} = W_h^{∼3} ⊂ W_h^{∼10} = Z_{h+1} ∩ X` (`eq:old-component`). -/
theorem Label.IsSmallOld.inCube_reducedRegion_oldOrder_add_one {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    C.InCube (P.oldOrder n + 1) 100 (ℓ.reducedRegion P X (P.oldOrder n + 1)) := by
  refine (hX.inCube_inter _ (Nat.le_succ _) hX.oldOrder_lt).mono ?_
  rw [hX.Z_inter _ le_rfl hX.oldOrder_lt, reducedRegion_of_le_baseOrder (Nat.lt_succ_self _)
    hX.isActive.oldOrder_lt_baseOrder hX.oldOrder_lt, Nat.succ_sub_one]
  exact oldNbhd_mono (by norm_num)

namespace CubeTestParams.BoxLandauProperty

variable {K : CubeTestParams C G} {F : GField G C.size} {ρ B₆ b : ℝ}

/-- **The plaquettes of a field with the Landau gauge of `prop:box-background`(iv)** (Core,
`prop:wilson-terms`, step (1)): at most `10 b (a₀/a_n)²` where the corners lie in the set of the
bounds, by `cor:moved-plaquette` at the trivial configuration. -/
theorem plaqDev_le {hn : n ≤ C.k} {Λ T : Finset (Site C.size)}
    (H : K.BoxLandauProperty n hn Λ T F ρ B₆ b) (hTΛ : T ⊆ Λ) (hb : b ≤ 1 / 512)
    {p : Site C.size × Fin 4 × Fin 4} (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ T) :
    (plaqDev F p : ℝ) ≤ 10 * b * (C.spacing 0 / C.spacing n) ^ 2 := by
  obtain ⟨u, -, hu⟩ := H.exists_gauge
  have hb₀ : 0 ≤ b := (mul_nonneg (C.spacing_pos n).le (norm_nonneg _)).trans
    (H.norm_le 0 p.1 (hp (mem_plaqCorners_self ..)))
  have hone : ((plaq (1 : Config N C.size) p.2.1 p.2.2 p.1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = 1 := by simp [plaq]
  have h := MovedPlaquette.moved_plaquette G (NeZero.pos N) (1 : Config N C.size)
    (fun _ _ ↦ G.carrier.one_mem) (K.boxForm n hn Λ F ρ B₆) p.2.1 p.2.2 p.1 (C.spacing_pos 0)
    (C.spacing_monotone (Nat.zero_le n)) le_rfl hb₀
    (by rw [hone, sub_self, SupportCont.hs_zero, zero_mul])
    (H.norm_le _ _ (hp (by simp [plaqCorners]))) (H.norm_le _ _ (hp (by simp [plaqCorners])))
    (H.norm_le _ _ (hp (by simp [plaqCorners]))) (H.norm_le _ _ (hp (by simp [plaqCorners])))
    (H.norm_Dfw_le _ _ _ (hp (by simp [plaqCorners])))
    (H.norm_Dfw_le _ _ _ (hp (by simp [plaqCorners]))) (by norm_num) hb
  have he : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (F.gauge u).toConfig
      (MovedPlaquette.move 1 (K.boxForm n hn Λ F ρ B₆) (C.spacing 0)) := fun c hcp ↦ by
    rw [DirectAction.move_eq_expMul, RetainedSmallField.SignedPerm.expMul_eq_moveC]
    exact hu c (bondsIn_mono (hp.trans hTΛ) hcp)
  rw [← plaqDev_gauge F u, coe_plaqDev, plaq_congr_of_bondsIn he Subset.rfl]
  exact (hone ▸ h.1).trans (hone ▸ h.2)

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The action of the background of the box with the weight `ζ₁`** (Core, `prop:wilson-terms`,
step (1)): `0 ≤ A(ζ₁, U^r_0) ≤ 300 (100 L M R_{h+1})⁴ (b L^{-2N})²` for a field with the Landau
gauge of `prop:box-background`(iv) and the bound `b ≤ 1/512`. -/
theorem re_plaquetteActionOn_mem_Icc (hX : ℓ.IsSmallOld P X)
    (H : K.BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox P X) (ℓ.reducedRegion P X n) F ρ B₆ b)
    (hb : b ≤ 1 / 512) (W : Finset (Site C.size)) :
    (plaquetteActionOn W (ℓ.boxOldActionWeight P X) F.toConfig).re ∈
      Set.Icc 0 (300 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
        (b * (C.L : ℝ)⁻¹ ^ (2 * P.depth)) ^ 2) := by
  set A := ℓ.reducedRegion P X (P.oldOrder n + 1) with hA
  set t : ℝ := C.spacing 0 / C.spacing n with ht
  have hAn : A ⊆ ℓ.reducedRegion P X n := hX.reducedRegion_mono (Nat.le_succ _) hX.oldOrder_lt
  rw [re_plaquetteActionOn_eq_sum]
  refine ⟨sum_nonneg fun p _ ↦ mul_nonneg Label.boxOldActionWeight_mem_Icc.1 (by positivity), ?_⟩
  rw [← sum_filter_of_ne (p := fun p ↦ ℓ.boxOldActionWeight P X p ≠ 0)
    fun p _ h ↦ left_ne_zero_of_mul h]
  set Q := {p ∈ plaquettesIn W | ℓ.boxOldActionWeight P X p ≠ 0} with hQ
  have hQA {p} (hp : p ∈ Q) : plaqCorners p.1 p.2.1 p.2.2 ⊆ A :=
    Label.plaqCorners_subset_reducedRegion (mem_filter.1 hp).2
  have hterm : ∀ p ∈ Q, ℓ.boxOldActionWeight P X p * ((plaqDev F p : ℝ) ^ 2 / 2) ≤
      50 * b ^ 2 * t ^ 4 := fun p hp ↦ by
    refine (mul_le_of_le_one_left (by positivity) Label.boxOldActionWeight_mem_Icc.2).trans ?_
    have h := H.plaqDev_le hX.reducedRegion_self_subset_treatedBox hb ((hQA hp).trans hAn)
    calc (plaqDev F p : ℝ) ^ 2 / 2 ≤ (10 * b * t ^ 2) ^ 2 / 2 := by gcongr
      _ = _ := by ring
  have hcard : (#A : ℝ) * t ^ 4 ≤
      (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 * (C.L : ℝ)⁻¹ ^ (4 * P.depth) := by
    have h := hX.inCube_reducedRegion_oldOrder_add_one.card_mul_le le_rfl le_rfl
    have hL : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
    have hn : P.oldOrder n + P.depth = n := by
      have := hX.isActive.one_le_oldOrder
      unfold OperationParams.oldOrder at this ⊢
      omega
    have hn' : (C.L : ℝ) ^ n = (C.L : ℝ) ^ P.oldOrder n * (C.L : ℝ) ^ P.depth := by
      rw [← pow_add, hn]
    have h₀ := (C.spacing_pos 0).ne'
    have e : t ^ 4 =
        (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 4 * (C.L : ℝ)⁻¹ ^ (4 * P.depth) := by
      rw [ht, C.spacing_eq_pow_mul n, C.spacing_eq_pow_mul (P.oldOrder n), hn']
      field_simp
      rw [one_div, inv_pow, pow_mul', mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hL))]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  calc _ ≤ ∑ p ∈ Q, 50 * b ^ 2 * t ^ 4 := sum_le_sum hterm
    _ ≤ 6 * ∑ x ∈ Q.image Prod.fst, 50 * b ^ 2 * t ^ 4 :=
        sum_le_six_mul_sum_image_fst (fun p hp ↦ (mem_plaquettesIn.1 (mem_filter.1 hp).1).1)
          (f := fun _ ↦ 50 * b ^ 2 * t ^ 4) fun _ ↦ by positivity
    _ ≤ 6 * ∑ x ∈ A, 50 * b ^ 2 * t ^ 4 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
          fun _ _ _ ↦ by positivity) (by norm_num)
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact hQA hp (mem_plaqCorners_self ..)
    _ = 300 * b ^ 2 * (#A * t ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ 300 * b ^ 2 * _ := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

end CubeTestParams.BoxLandauProperty

end CoreLean.WilsonLoop
