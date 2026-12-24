/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: `prop:relative-average-order`(i), the locality.

Part 7 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
module

public import CoreLean.RelativeAverageKernelsTransports

@[expose] public section

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### `prop:relative-average-order`(i), the locality -/

lemma Hw_succ_self (h l : ℕ) : Hw h (l + 1) l = Lz h ^ l * h := by
  have e := two_Hw h (l + 1) l
  have : 2 * Hw h (l + 1) l = 2 * (Lz h ^ l * h) := by rw [e, pow_succ]; unfold Lz; ring
  omega

/-- The blocks of order `l` of the ends of a bond of the box of a bond `c'` of the level `l + 1` lie in the blocks of
order `l + 1` of the ends of `c'`. -/
lemma subR_mono {h l m : ℕ} {ρ ν : Fin 4} {x x' w : Fin 4 → ℤ}
    (hw : LatticePaths.InBox (loD h) (hiD h ρ ρ) w) (hw' : LatticePaths.InBox (loD h) (hiD h ρ ρ) (w + Pi.single ν 1))
    (hx : RegularAverages.InR h l ν ν m (x' - (x + Lz h ^ l • w))) :
    RegularAverages.InR h (l + 1) ρ ρ m (x' - x) := by
  have hadd := Hw_add h (l + 1) l m
  have hs := Hw_succ_self h l
  have hQ : 0 < Lz h ^ l := pow_pos (Lz_pos h) l
  have hpow : Lz h ^ (l + 1) = Lz h ^ l * (2 * h + 1) := by rw [pow_succ]; rfl
  intro σ
  have a := hx σ
  have b := hw σ
  have b' := hw' σ
  simp only [loD, hiD, or_self, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at a b b' ⊢
  rw [hadd, hs]
  by_cases hσρ : σ = ρ
  · subst hσρ
    simp only [↓reduceIte] at b b' ⊢
    rw [hpow]
    by_cases hσν : σ = ν
    · subst hσν
      simp only [↓reduceIte, mul_one] at a b'
      have h1 : Lz h ^ l * (-(h : ℤ)) ≤ Lz h ^ l * w σ := mul_le_mul_of_nonneg_left b.1 hQ.le
      have h2 : Lz h ^ l * (w σ + 1) ≤ Lz h ^ l * (3 * h + 1) := mul_le_mul_of_nonneg_left b'.2 hQ.le
      constructor <;> nlinarith
    · simp only [hσν, ↓reduceIte, add_zero, zero_add] at a b'
      have h1 : Lz h ^ l * (-(h : ℤ)) ≤ Lz h ^ l * w σ := mul_le_mul_of_nonneg_left b.1 hQ.le
      have h2 : Lz h ^ l * w σ ≤ Lz h ^ l * (3 * h + 1) := mul_le_mul_of_nonneg_left b.2 hQ.le
      constructor <;> nlinarith
  · simp only [hσρ, ↓reduceIte] at b b' ⊢
    by_cases hσν : σ = ν
    · subst hσν
      simp only [↓reduceIte, mul_one] at a b'
      have h1 : Lz h ^ l * (-(h : ℤ)) ≤ Lz h ^ l * w σ := mul_le_mul_of_nonneg_left b.1 hQ.le
      have h2 : Lz h ^ l * (w σ + 1) ≤ Lz h ^ l * h := mul_le_mul_of_nonneg_left b'.2 hQ.le
      constructor <;> nlinarith
    · simp only [hσν, ↓reduceIte, add_zero, zero_add] at a b'
      have h1 : Lz h ^ l * (-(h : ℤ)) ≤ Lz h ^ l * w σ := mul_le_mul_of_nonneg_left b.1 hQ.le
      have h2 : Lz h ^ l * w σ ≤ Lz h ^ l * h := mul_le_mul_of_nonneg_left b.2 hQ.le
      constructor <;> nlinarith

/-- **The locality of the forms of the levels**: for two families of forms with the same backgrounds and the
relations `B_{l+1} = (1/i) log 𝓜_{V_l}(B_l)` on the regions, if the forms of the level `0` agree on the bonds with both
ends in `Bˡ(c'₋) ∪ Bˡ(c'₊)`, then the forms of the level `l` agree at `c'`: `A^{(l)}(c')` is formed from `A` on these
bonds (`prop:relative-average-order`(i)). -/
theorem forms_local (h nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (hn : ∀ l, 4 * h + 4 ≤ nn l)
    (base : ∀ l, Site (nn l)) (V : ∀ l, Config N (nn l)) (B B' : ∀ l, Fin 4 → Site (nn l) → Mat)
    (hrel : ∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
      B (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (B l) (img h (base l) l x) ρ h ∧
      B' (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (B' l) (img h (base l) l x) ρ h) :
    ∀ l, l ≤ nl → ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      (∀ ν x', Lat (Lz h) 0 x' → RegularAverages.InR h l ρ ρ 0 (x' - x) →
        RegularAverages.InR h l ρ ρ 0 (x' + Pi.single ν 1 - x) →
        B 0 ν (img h (base 0) 0 x') = B' 0 ν (img h (base 0) 0 x')) →
      B l ρ (img h (base l) l x) = B' l ρ (img h (base l) l x) := by
  classical
  intro l
  induction l with
  | zero =>
    intro _ ρ x hx _ _ hag
    refine hag ρ x hx (fun σ => ?_) (fun σ => ?_)
    · simp only [Hw, Pi.sub_apply, sub_self, pow_zero, Int.zero_ediv, neg_zero, add_zero, or_self, le_refl,
        true_and]
      split_ifs <;> simp
    · simp only [Hw, Pi.add_apply, Pi.sub_apply, Pi.single_apply, pow_zero, sub_self, Int.zero_ediv]
      split_ifs <;> simp_all
  | succ l ih =>
    intro hl ρ x hx q0 q1 hag
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨hB, hB'⟩ := hrel l hll ρ x hx q0 q1
    rw [hB, hB', relLog_box hn2 (V l) _ ρ (B l), relLog_box hn2 (V l) _ ρ (B' l)]
    congr 1
    funext ν z
    by_cases hb : BoxBond (img h (base l) l x) h ρ ν z
    · rw [restrictF_box_apply _ hb, restrictF_box_apply _ hb]
      obtain ⟨hm, hm'⟩ := box_bond (hn l) hb
      obtain ⟨x'', hx'', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
      -- the bond `(x'', ν)` of the box is `x + Lˡm` with `m = rep(img x, z)`; its blocks lie in those of `c'`
      have hxl := CoreLean.AxialStraightLattice.lat_le hx
      set m := rep (img h (base l) l x) h (img h (base l) l x'')
      have hx''eq : img h (base l) l x'' = img h (base l) l (x + Lz h ^ l • m) := by
        rw [← img_add (base l) hxl, StraightExtension.ofs_rep]
      have hxx : x + Lz h ^ l • m = x'' ∨ True := Or.inr trivial
      rw [hx''eq]
      refine ih hll.le ν (x + Lz h ^ l • m) (lat_add_smul hxl m) (rg_of_bond q0 q1 hm) ?_ ?_
      · have e : x + Lz h ^ l • m + Lz h ^ l • Pi.single ν 1 = x + Lz h ^ l • (m + Pi.single ν 1) := by
          rw [smul_add, add_assoc]
        rw [e]; exact rg_of_bond q0 q1 hm'
      · intro ν' x' hx' s0 s1
        exact hag ν' x' hx' (subR_mono hm hm' s0) (subR_mono hm hm' s1)
    · rw [restrictF_box_apply' _ hb, restrictF_box_apply' _ hb]


/-- `average_differentiableAt` with the gauge form near `a₀` only. -/
theorem average_differentiableAt' {n : ℕ} [NeZero n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Wf : E → Config N n) (V : Config N n) (Bf : E → Fin 4 → Site n → Mat) (gf : E → Site n → GLN) (a₀ : E)
    {ρ : Fin 4} {z : Site n}
    (hW : ∀ᶠ a in 𝓝 a₀, Wf a ρ z = ((moveC V (Bf a)).gauge (gf a)) ρ z)
    (hB : DifferentiableAt ℂ (fun a => Bf a ρ z) a₀)
    (hg0 : DifferentiableAt ℂ (fun a => ((gf a z : GLN) : Mat)) a₀)
    (hg1 : DifferentiableAt ℂ (fun a => ((gf a (z + unit n ρ) : GLN) : Mat)) a₀) :
    DifferentiableAt ℂ (fun a => ((Wf a ρ z : GLN) : Mat)) a₀ := by
  have hev : (fun a => ((Wf a ρ z : GLN) : Mat)) =ᶠ[𝓝 a₀] fun a => ((gf a z : GLN) : Mat) *
      (exp (Complex.I • Bf a ρ z) * ((V ρ z : GLN) : Mat)) * (((gf a (z + unit n ρ))⁻¹ : GLN) : Mat) := by
    filter_upwards [hW] with a ha
    rw [ha, Config.gauge, moveC, Units.val_mul, Units.val_mul, Units.val_mul, expU_val]
  refine (hev.differentiableAt_iff).2 ?_
  exact (hg0.mul (((exp_analytic _).differentiableAt.comp a₀ (hB.const_smul Complex.I)).mul
    (differentiableAt_const _))).mul (inv_differentiableAt hg1)

/-- **The backgrounds of the levels are Lipschitz continuous in `A'`** (the per-level hypothesis of `order_v_lip` from the
data on `T^{(i)}`): for families `a ↦ B(a), 𝐠(a), W(a)` of the forms, gauge transformations, and averages
`W(a)_l = M^l(e^{ia}U)` of the pairs `(0, a)`, `a` in the ball of radius `R = tL^{-n}` of the forms of the level `0`, with
`t ≤ c`, the fluctuations `A'(a)_l = (1/i) Log(W(a)_lU_l⁻¹)` satisfy
`‖A'(a₁)_l - A'(a₂)_l‖ ≤ 2(4C₁ + 4)L^{-(n-l)}·Lⁿ‖a₁ - a₂‖` for `‖a₁‖, ‖a₂‖ ≤ R/2`: by `lip_half_ball` from their
holomorphy (`forms_differentiableAt`, `gauge_differentiableAt`, `average_differentiableAt`, `logRatio_differentiableAt`)
and their bound (`background_levels`). -/
theorem background_lip (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U : ∀ l, Config N (nn l))
      (Bf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Fin 4 → Site (nn l) → Mat)
      (gf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Site (nn l) → GLN)
      (Wf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Config N (nn l)) (a₀ : ℕ → ℝ) (t e₀ : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        U (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (U l) (img h (base l) l x) ρ h ∧
        ∀ a, Wf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (Wf a l) (img h (base l) l x) ρ h ∧
          Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (U l) (Bf a l) (img h (base l) l x) ρ h) →
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x → ∀ a,
        gf a (l + 1) (img h (base (l + 1)) (l + 1) x) =
          gf a l (img h (base l) l x) * siteFactor (U l) (Bf a l) (img h (base l) l x) h) →
      (∀ a z, gf a 0 z = 1) →
      (∀ a ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
        Wf a 0 ρ (img h (base 0) 0 x) = moveC (U 0) (Bf a 0) ρ (img h (base 0) 0 x) ∧
        Bf a 0 ρ (img h (base 0) 0 x) = a ρ (img h (base 0) 0 x)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ a₀ l ≤ e₀ * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 < t → 0 ≤ e₀ → e₀ ≤ c → t ≤ c → C * (e₀ + 2 * t) ≤ 1 →
      ∀ l, l ≤ nl → ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
      ∀ a₁ a₂ : Fin 4 → Site (nn 0) → Mat,
        ‖a₁‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ / 2 → ‖a₂‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ / 2 →
        ‖(1 / Complex.I) • LogM (((Wf a₁ l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat)) -
          (1 / Complex.I) • LogM (((Wf a₂ l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat))‖ ≤
          2 * (4 * C₁ + 4) * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹ * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl * ‖a₁ - a₂‖) := by
  obtain ⟨cF, hcF, hFD⟩ := forms_differentiableAt (N := N) h
  obtain ⟨cG, hcG, hGD⟩ := gauge_differentiableAt (N := N) h
  obtain ⟨cH, CH, C₁H, hcH, hCH, hC₁H, hH⟩ := order_H (N := N) h hh
  obtain ⟨cb, Cb, C₁b, hcb, hCb, hC₁b, hBL⟩ := background_levels (N := N) h hh
  set c := min (min (min (cF / 4) (cG / 4)) (min (cH / 4) (cb / 4)))
    (min (1 / (256 * (C₁H + 1))) (1 / (1024 * (2 * C₁b + 2)))) with hc_def
  have k1 : c ≤ cF / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : c ≤ cG / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : c ≤ cH / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : c ≤ cb / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k5 : c ≤ 1 / (256 * (C₁H + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have k6 : c ≤ 1 / (1024 * (2 * C₁b + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  refine ⟨c, max CH Cb, C₁b, hc0, hCH.trans (le_max_left _ _), hC₁b, ?_⟩
  intro nl μ nn _ hn base U Bf gf Wf a₀ t e₀ hU hdat hgr hg0 h0 ha ht he hec htc hCE l hl ρ x hx q0 q1 a₁ a₂ ha₁ ha₂
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL0 : 0 < Lr := by positivity
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by rw [hLr]; push_cast; linarith))
  set R := t * (Lr ^ nl)⁻¹ with hR
  have hR0 : 0 < R := by positivity
  -- the conditions at every `a` of the ball
  have hCEH : CH * (e₀ + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hCE
  have hCEb : Cb * (e₀ + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hCE
  have hC₁Ht : C₁H * t ≤ 1 / 256 := by
    calc C₁H * t ≤ (C₁H + 1) * (1 / (256 * (C₁H + 1))) := mul_le_mul (by linarith) (htc.trans k5) ht.le (by positivity)
      _ = 1 / 256 := by field_simp
  have hC₁bt : (2 * C₁b + 2) * t ≤ 1 / 1024 := by
    calc (2 * C₁b + 2) * t ≤ (2 * C₁b + 2) * (1 / (1024 * (2 * C₁b + 2))) := by gcongr; linarith
      _ = 1 / 1024 := by field_simp
  have hB0 : ∀ a : Fin 4 → Site (nn 0) → Mat, ‖a‖ < R → ∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x →
      Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) → ‖Bf a 0 ν (img h (base 0) 0 x)‖ ≤ t * (Lr ^ nl)⁻¹ :=
    fun a haR ν x hx q0 q1 => by
      rw [(h0 a ν x hx q0 q1).2]
      exact ((norm_le_pi_norm (a ν) _).trans (norm_le_pi_norm a ν)).trans haR.le
  -- the gauge form, the forms bound, and the gauge transformations at every `a` of the ball
  have hHa : ∀ a : Fin 4 → Site (nn 0) → Mat, ‖a‖ < R → ∀ l, l ≤ nl →
      (∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
        Wf a l ρ (img h (base l) l x) = ((moveC (U l) (Bf a l)).gauge (gf a l)) ρ (img h (base l) l x) ∧
        ‖Bf a l ρ (img h (base l) l x)‖ ≤ 2 * t * (Lr ^ (nl - l))⁻¹) ∧
      (∀ x, Lat (Lz h) l x → Rg h nl μ l x →
        ∃ G : Mat, gf a l (img h (base l) l x) = expU (Complex.I • G) ∧ ‖G‖ ≤ C₁H * t * (Lr ^ (nl - l))⁻¹) :=
    fun a haR => by
      have hH' := hH nl μ nn hn base U U (Wf a) (fun _ => 0) (Bf a) (gf a) a₀ (fun _ => 0) t e₀ hU
        (fun l _ ν x _ _ _ => by rw [moveC_zero])
        (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
        (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
        (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).1)
        (fun ρ x hx q0 q1 => (h0 a ρ x hx q0 q1).1)
        (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).2)
        (fun l hl x hx q0 => hgr l hl x hx q0 a) (hg0 a)
        (fun l hl => ⟨(ha l hl).1, le_rfl, by simpa using (ha l hl).2⟩) ht.le he (hec.trans (k3.trans (by linarith)))
        (by linarith) hCEH hC₁Ht (hB0 a haR)
      exact hH'
  -- the fluctuations and their bound on the ball
  set F : (Fin 4 → Site (nn 0) → Mat) → Mat := fun a =>
    (1 / Complex.I) • LogM (((Wf a l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat)) with hF
  have hFbound : ∀ a ∈ ball (0 : Fin 4 → Site (nn 0) → Mat) R, ‖F a‖ ≤ (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ := by
    intro a haR
    rw [mem_ball, dist_zero_right] at haR
    obtain ⟨Bt, hBt, hBtn⟩ := hBL nl μ nn hn base U (Wf a) (Bf a) (gf a) a₀ t e₀ hU
      (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).1) (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).1) (fun ρ x hx q0 q1 => (h0 a ρ x hx q0 q1).1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).2) (fun l hl x hx q0 => hgr l hl x hx q0 a)
      (hg0 a) ha ht.le he (hec.trans (k4.trans (by linarith))) (by linarith) hCEb hC₁bt (hB0 a haR) l hl ρ x hx q0 q1
    have hBts : ‖Bt‖ < Real.log 2 := by
      have := Real.log_two_gt_d9
      have h1 : (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ ≤ (4 * C₁b + 4) * t :=
        mul_le_of_le_one_right (by positivity) (hp1 (nl - l))
      linarith only [hBtn, h1, hC₁bt, this]
    have hval : F a = Bt := by
      simp only [hF]
      rw [hBt, mul_inv_cancel_right]
      exact order_iv rfl hBts
    rw [hval]; exact hBtn
  -- the holomorphy on the ball
  have hFd : DifferentiableOn ℂ F (ball 0 R) := by
    intro a₃ ha₃
    rw [mem_ball, dist_zero_right] at ha₃
    have hH3 := hHa a₃ ha₃
    have hforms := hFD nl μ nn hn base U U (fun _ => 0) Bf a₃ a₀ (fun _ => 0) (fun l => 2 * t * (Lr ^ (nl - l))⁻¹) hU
      (fun l hl ν x hx q0 q1 => ⟨by rw [moveC_zero], ((hH3 l hl.le).1 ν x hx q0 q1).2⟩)
      (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
      (fun l hl => by
        obtain ⟨h1, h2⟩ := ha l hl
        have : e₀ * (Lr ^ (nl - l))⁻¹ ≤ e₀ := by have := hp1 (nl - l); nlinarith
        have : 2 * t * (Lr ^ (nl - l))⁻¹ ≤ 2 * t := by have := hp1 (nl - l); nlinarith
        refine ⟨h1, le_rfl, by linarith [hec.trans k1], hcF.le, by positivity, by linarith [htc.trans k1]⟩)
      (fun l hl ρ x hx q0 q1 a => ((hdat l hl ρ x hx q0 q1).2.2 a).2)
      (fun ν x hx q0 q1 => by
        have e : (fun a : Fin 4 → Site (nn 0) → Mat => Bf a 0 ν (img h (base 0) 0 x)) =
            fun a => a ν (img h (base 0) 0 x) := funext fun a => (h0 a ν x hx q0 q1).2
        rw [e]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn 0) => Mat) (img h (base 0) 0 x)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (nn 0) → Mat) ν)).differentiableAt)
    have hgauge := hGD nl μ nn hn base U U (fun _ => 0) Bf gf a₃ a₀ (fun _ => 0)
      (fun l => 2 * t * (Lr ^ (nl - l))⁻¹) hU
      (fun l hl ν x hx q0 q1 => ⟨by rw [moveC_zero], ((hH3 l hl.le).1 ν x hx q0 q1).2, hforms l hl.le ν x hx q0 q1⟩)
      (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
      (fun l hl => by
        obtain ⟨h1, h2⟩ := ha l hl
        have : e₀ * (Lr ^ (nl - l))⁻¹ ≤ e₀ := by have := hp1 (nl - l); nlinarith
        have : 2 * t * (Lr ^ (nl - l))⁻¹ ≤ 2 * t := by have := hp1 (nl - l); nlinarith
        refine ⟨h1, le_rfl, by linarith [hec.trans k2], hcG.le, by positivity, by linarith [htc.trans k2]⟩)
      (fun l hl x hx q0 a => hgr l hl x hx q0 a)
      (fun x hx q0 => by simp only [hg0]; exact differentiableAt_const _)
    have hWd := average_differentiableAt' (fun a => Wf a l) (U l) (fun a => Bf a l) (fun a => gf a l) a₃
      (ρ := ρ) (z := img h (base l) l x)
      (by
        filter_upwards [isOpen_ball.mem_nhds (show a₃ ∈ ball (0 : Fin 4 → Site (nn 0) → Mat) R by
          rw [mem_ball, dist_zero_right]; exact ha₃)] with a haR
        rw [mem_ball, dist_zero_right] at haR
        exact ((hHa a haR l hl).1 ρ x hx q0 q1).1)
      (hforms l hl ρ x hx q0 q1) (hgauge l hl x hx q0)
      (by rw [img_unit (base l) hx]; exact hgauge l hl _ (lat_add_smul hx _) q1)
    -- `W(a₃)U⁻¹` is within `1` of `id`
    obtain ⟨Bt, hBt, hBtn⟩ := hBL nl μ nn hn base U (Wf a₃) (Bf a₃) (gf a₃) a₀ t e₀ hU
      (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).1) (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a₃).1) (fun ρ x hx q0 q1 => (h0 a₃ ρ x hx q0 q1).1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a₃).2) (fun l hl x hx q0 => hgr l hl x hx q0 a₃)
      (hg0 a₃) ha ht.le he (hec.trans (k4.trans (by linarith))) (by linarith) hCEb hC₁bt (hB0 a₃ ha₃) l hl ρ x hx q0 q1
    have hBt8 : ‖Complex.I • Bt‖ ≤ 1 / 4 := by
      rw [CoreLean.norm_I_smul]
      have h1 : (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ ≤ (4 * C₁b + 4) * t :=
        mul_le_of_le_one_right (by positivity) (hp1 (nl - l))
      linarith only [hBtn, h1, hC₁bt]
    have h1 : ‖((Wf a₃ l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat) - 1‖ < 1 := by
      rw [hBt, mul_inv_cancel_right, expU_val]
      have h2 := (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • Bt)).trans
        (exp_sub_one_le_two_mul (norm_nonneg _) hBt8 (by norm_num))
      linarith only [h2, hBt8]
    exact (logRatio_differentiableAt (fun a => Wf a l ρ (img h (base l) l x)) (U l ρ (img h (base l) l x))
      hWd h1).differentiableWithinAt
  -- Cauchy's estimate
  have hlip := lip_half_ball hR0 hFd hFbound ha₁ ha₂
  calc ‖F a₁ - F a₂‖ ≤ 2 * ((4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹) / R * ‖a₁ - a₂‖ := hlip
    _ = 2 * (4 * C₁b + 4) * (Lr ^ (nl - l))⁻¹ * (Lr ^ nl * ‖a₁ - a₂‖) := by
        rw [hR]; field_simp


/-- **The fluctuations of the levels are holomorphic in `A'`** (the proof of `lem:average-kernels`: "`𝐖 = 𝐔^{(l)}(c')U_l(c')⁻¹`
is a holomorphic function of `A'`"): under the hypotheses of `background_lip`, `A'(a)_l = (1/i) Log(W(a)_lU_l⁻¹)` is
holomorphic on the ball of radius `R = tL^{-n}` of the forms of the level `0` and at most `(4C₁ + 4)tL^{-(n-l)}` there. -/
theorem fluct_holo (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₁ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U : ∀ l, Config N (nn l))
      (Bf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Fin 4 → Site (nn l) → Mat)
      (gf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Site (nn l) → GLN)
      (Wf : (Fin 4 → Site (nn 0) → Mat) → ∀ l, Config N (nn l)) (a₀ : ℕ → ℝ) (t e₀ : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        U (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (U l) (img h (base l) l x) ρ h ∧
        ∀ a, Wf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (Wf a l) (img h (base l) l x) ρ h ∧
          Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (U l) (Bf a l) (img h (base l) l x) ρ h) →
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x → ∀ a,
        gf a (l + 1) (img h (base (l + 1)) (l + 1) x) =
          gf a l (img h (base l) l x) * siteFactor (U l) (Bf a l) (img h (base l) l x) h) →
      (∀ a z, gf a 0 z = 1) →
      (∀ a ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
        Wf a 0 ρ (img h (base 0) 0 x) = moveC (U 0) (Bf a 0) ρ (img h (base 0) 0 x) ∧
        Bf a 0 ρ (img h (base 0) 0 x) = a ρ (img h (base 0) 0 x)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ a₀ l ≤ e₀ * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 < t → 0 ≤ e₀ → e₀ ≤ c → t ≤ c → C * (e₀ + 2 * t) ≤ 1 →
      ∀ l, l ≤ nl → ∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
        DifferentiableOn ℂ (fun a : Fin 4 → Site (nn 0) → Mat =>
          (1 / Complex.I) • LogM (((Wf a l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat)))
          (ball 0 (t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹)) ∧
        ∀ a ∈ ball (0 : Fin 4 → Site (nn 0) → Mat) (t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹),
          ‖(1 / Complex.I) • LogM (((Wf a l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat))‖ ≤
            (4 * C₁ + 4) * t * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹ := by
  obtain ⟨cF, hcF, hFD⟩ := forms_differentiableAt (N := N) h
  obtain ⟨cG, hcG, hGD⟩ := gauge_differentiableAt (N := N) h
  obtain ⟨cH, CH, C₁H, hcH, hCH, hC₁H, hH⟩ := order_H (N := N) h hh
  obtain ⟨cb, Cb, C₁b, hcb, hCb, hC₁b, hBL⟩ := background_levels (N := N) h hh
  set c := min (min (min (cF / 4) (cG / 4)) (min (cH / 4) (cb / 4)))
    (min (1 / (256 * (C₁H + 1))) (1 / (1024 * (2 * C₁b + 2)))) with hc_def
  have k1 : c ≤ cF / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : c ≤ cG / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : c ≤ cH / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : c ≤ cb / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k5 : c ≤ 1 / (256 * (C₁H + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have k6 : c ≤ 1 / (1024 * (2 * C₁b + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  refine ⟨c, max CH Cb, C₁b, hc0, hCH.trans (le_max_left _ _), hC₁b, ?_⟩
  intro nl μ nn _ hn base U Bf gf Wf a₀ t e₀ hU hdat hgr hg0 h0 ha ht he hec htc hCE l hl ρ x hx q0 q1
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL0 : 0 < Lr := by positivity
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by rw [hLr]; push_cast; linarith))
  set R := t * (Lr ^ nl)⁻¹ with hR
  have hR0 : 0 < R := by positivity
  -- the conditions at every `a` of the ball
  have hCEH : CH * (e₀ + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hCE
  have hCEb : Cb * (e₀ + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hCE
  have hC₁Ht : C₁H * t ≤ 1 / 256 := by
    calc C₁H * t ≤ (C₁H + 1) * (1 / (256 * (C₁H + 1))) := mul_le_mul (by linarith) (htc.trans k5) ht.le (by positivity)
      _ = 1 / 256 := by field_simp
  have hC₁bt : (2 * C₁b + 2) * t ≤ 1 / 1024 := by
    calc (2 * C₁b + 2) * t ≤ (2 * C₁b + 2) * (1 / (1024 * (2 * C₁b + 2))) := by gcongr; linarith
      _ = 1 / 1024 := by field_simp
  have hB0 : ∀ a : Fin 4 → Site (nn 0) → Mat, ‖a‖ < R → ∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x →
      Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) → ‖Bf a 0 ν (img h (base 0) 0 x)‖ ≤ t * (Lr ^ nl)⁻¹ :=
    fun a haR ν x hx q0 q1 => by
      rw [(h0 a ν x hx q0 q1).2]
      exact ((norm_le_pi_norm (a ν) _).trans (norm_le_pi_norm a ν)).trans haR.le
  -- the gauge form, the forms bound, and the gauge transformations at every `a` of the ball
  have hHa : ∀ a : Fin 4 → Site (nn 0) → Mat, ‖a‖ < R → ∀ l, l ≤ nl →
      (∀ ρ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ρ 1) →
        Wf a l ρ (img h (base l) l x) = ((moveC (U l) (Bf a l)).gauge (gf a l)) ρ (img h (base l) l x) ∧
        ‖Bf a l ρ (img h (base l) l x)‖ ≤ 2 * t * (Lr ^ (nl - l))⁻¹) ∧
      (∀ x, Lat (Lz h) l x → Rg h nl μ l x →
        ∃ G : Mat, gf a l (img h (base l) l x) = expU (Complex.I • G) ∧ ‖G‖ ≤ C₁H * t * (Lr ^ (nl - l))⁻¹) :=
    fun a haR => by
      have hH' := hH nl μ nn hn base U U (Wf a) (fun _ => 0) (Bf a) (gf a) a₀ (fun _ => 0) t e₀ hU
        (fun l _ ν x _ _ _ => by rw [moveC_zero])
        (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
        (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
        (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).1)
        (fun ρ x hx q0 q1 => (h0 a ρ x hx q0 q1).1)
        (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).2)
        (fun l hl x hx q0 => hgr l hl x hx q0 a) (hg0 a)
        (fun l hl => ⟨(ha l hl).1, le_rfl, by simpa using (ha l hl).2⟩) ht.le he (hec.trans (k3.trans (by linarith)))
        (by linarith) hCEH hC₁Ht (hB0 a haR)
      exact hH'
  -- the fluctuations and their bound on the ball
  set F : (Fin 4 → Site (nn 0) → Mat) → Mat := fun a =>
    (1 / Complex.I) • LogM (((Wf a l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat)) with hF
  have hFbound : ∀ a ∈ ball (0 : Fin 4 → Site (nn 0) → Mat) R, ‖F a‖ ≤ (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ := by
    intro a haR
    rw [mem_ball, dist_zero_right] at haR
    obtain ⟨Bt, hBt, hBtn⟩ := hBL nl μ nn hn base U (Wf a) (Bf a) (gf a) a₀ t e₀ hU
      (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).1) (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).1) (fun ρ x hx q0 q1 => (h0 a ρ x hx q0 q1).1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a).2) (fun l hl x hx q0 => hgr l hl x hx q0 a)
      (hg0 a) ha ht.le he (hec.trans (k4.trans (by linarith))) (by linarith) hCEb hC₁bt (hB0 a haR) l hl ρ x hx q0 q1
    have hBts : ‖Bt‖ < Real.log 2 := by
      have := Real.log_two_gt_d9
      have h1 : (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ ≤ (4 * C₁b + 4) * t :=
        mul_le_of_le_one_right (by positivity) (hp1 (nl - l))
      nlinarith
    have hval : F a = Bt := by
      simp only [hF]
      rw [hBt, mul_inv_cancel_right]
      exact order_iv rfl hBts
    rw [hval]; exact hBtn
  -- the holomorphy on the ball
  have hFd : DifferentiableOn ℂ F (ball 0 R) := by
    intro a₃ ha₃
    rw [mem_ball, dist_zero_right] at ha₃
    have hH3 := hHa a₃ ha₃
    have hforms := hFD nl μ nn hn base U U (fun _ => 0) Bf a₃ a₀ (fun _ => 0) (fun l => 2 * t * (Lr ^ (nl - l))⁻¹) hU
      (fun l hl ν x hx q0 q1 => ⟨by rw [moveC_zero], ((hH3 l hl.le).1 ν x hx q0 q1).2⟩)
      (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
      (fun l hl => by
        obtain ⟨h1, h2⟩ := ha l hl
        have : e₀ * (Lr ^ (nl - l))⁻¹ ≤ e₀ := by have := hp1 (nl - l); nlinarith
        have : 2 * t * (Lr ^ (nl - l))⁻¹ ≤ 2 * t := by have := hp1 (nl - l); nlinarith
        refine ⟨h1, le_rfl, by linarith [hec.trans k1], hcF.le, by positivity, by linarith [htc.trans k1]⟩)
      (fun l hl ρ x hx q0 q1 a => ((hdat l hl ρ x hx q0 q1).2.2 a).2)
      (fun ν x hx q0 q1 => by
        have e : (fun a : Fin 4 → Site (nn 0) → Mat => Bf a 0 ν (img h (base 0) 0 x)) =
            fun a => a ν (img h (base 0) 0 x) := funext fun a => (h0 a ν x hx q0 q1).2
        rw [e]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn 0) => Mat) (img h (base 0) 0 x)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (nn 0) → Mat) ν)).differentiableAt)
    have hgauge := hGD nl μ nn hn base U U (fun _ => 0) Bf gf a₃ a₀ (fun _ => 0)
      (fun l => 2 * t * (Lr ^ (nl - l))⁻¹) hU
      (fun l hl ν x hx q0 q1 => ⟨by rw [moveC_zero], ((hH3 l hl.le).1 ν x hx q0 q1).2, hforms l hl.le ν x hx q0 q1⟩)
      (fun l hl ρ x hx q0 q1 => ⟨(hdat l hl ρ x hx q0 q1).1, fun ν z _ => by simp⟩)
      (fun l hl => by
        obtain ⟨h1, h2⟩ := ha l hl
        have : e₀ * (Lr ^ (nl - l))⁻¹ ≤ e₀ := by have := hp1 (nl - l); nlinarith
        have : 2 * t * (Lr ^ (nl - l))⁻¹ ≤ 2 * t := by have := hp1 (nl - l); nlinarith
        refine ⟨h1, le_rfl, by linarith [hec.trans k2], hcG.le, by positivity, by linarith [htc.trans k2]⟩)
      (fun l hl x hx q0 a => hgr l hl x hx q0 a)
      (fun x hx q0 => by simp only [hg0]; exact differentiableAt_const _)
    have hWd := average_differentiableAt' (fun a => Wf a l) (U l) (fun a => Bf a l) (fun a => gf a l) a₃
      (ρ := ρ) (z := img h (base l) l x)
      (by
        filter_upwards [isOpen_ball.mem_nhds (show a₃ ∈ ball (0 : Fin 4 → Site (nn 0) → Mat) R by
          rw [mem_ball, dist_zero_right]; exact ha₃)] with a haR
        rw [mem_ball, dist_zero_right] at haR
        exact ((hHa a haR l hl).1 ρ x hx q0 q1).1)
      (hforms l hl ρ x hx q0 q1) (hgauge l hl x hx q0)
      (by rw [img_unit (base l) hx]; exact hgauge l hl _ (lat_add_smul hx _) q1)
    -- `W(a₃)U⁻¹` is within `1` of `id`
    obtain ⟨Bt, hBt, hBtn⟩ := hBL nl μ nn hn base U (Wf a₃) (Bf a₃) (gf a₃) a₀ t e₀ hU
      (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).1) (fun l hl ρ x hx q0 q1 => (hdat l hl ρ x hx q0 q1).2.1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a₃).1) (fun ρ x hx q0 q1 => (h0 a₃ ρ x hx q0 q1).1)
      (fun l hl ρ x hx q0 q1 => ((hdat l hl ρ x hx q0 q1).2.2 a₃).2) (fun l hl x hx q0 => hgr l hl x hx q0 a₃)
      (hg0 a₃) ha ht.le he (hec.trans (k4.trans (by linarith))) (by linarith) hCEb hC₁bt (hB0 a₃ ha₃) l hl ρ x hx q0 q1
    have hBt8 : ‖Complex.I • Bt‖ ≤ 1 / 4 := by
      rw [CoreLean.norm_I_smul]
      have h1 : (4 * C₁b + 4) * t * (Lr ^ (nl - l))⁻¹ ≤ (4 * C₁b + 4) * t :=
        mul_le_of_le_one_right (by positivity) (hp1 (nl - l))
      nlinarith
    have h1 : ‖((Wf a₃ l ρ (img h (base l) l x) * (U l ρ (img h (base l) l x))⁻¹ : GLN) : Mat) - 1‖ < 1 := by
      rw [hBt, mul_inv_cancel_right, expU_val]
      have h2 := (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • Bt)).trans
        (exp_sub_one_le_two_mul (norm_nonneg _) hBt8 (by norm_num))
      linarith
    exact (logRatio_differentiableAt (fun a => Wf a l ρ (img h (base l) l x)) (U l ρ (img h (base l) l x))
      hWd h1).differentiableWithinAt
  exact ⟨hFd, hFbound⟩

end RelativeAverage
end CoreLean

end
