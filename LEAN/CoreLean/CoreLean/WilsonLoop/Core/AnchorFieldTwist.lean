module

public import CoreLean.WilsonLoop.Core.AnchorField
public import CoreLean.WilsonLoop.Core.CentreOuterHolder
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.FormModulus
public import CoreLean.WilsonLoop.Core.GluedFamilyTwist
public import CoreLean.WilsonLoop.Core.RotatedForm
public import CoreLean.WilsonLoop.Core.ZoneReadHolder

/-!
# The pair in the gauge which interpolates the values at the anchors

Let `l(X)` interpolate the values `X(y)` at the anchors of a label (`Label.IsAnchorField`), and let `‖X(y)‖ ≤ u_i` at the anchors of the layer `i`. The transformation `e^{il(X)}` has the sizes which `lem:membership-twist` asks for. The form of the transformed configuration over the same
gauge field is that of the product of `Ad_{e^{il}}A` and of a form of the size of `l(X)`. So the Hölder number in the layer `i` grows by a multiple of `u_i` only.

* `Label.IsAnchorField.twistSize`: the sizes.
* `twistedFirst_eq_neg_movedForm`: the form of the transformed configuration.
* `Label.IsAnchorField.hasHolderBound_twistedFirst`: the Hölder bound.

## References

* Core, `lem:twist-interpolation`, `lem:membership-twist`, `lem:product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The layers of a label -/

/-- The layer of a site on the torus is its layer in the sequence of the label. -/
theorem Label.sc_eq_of_inLayer {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) {i : ℕ} {x : Site C.size} (hx : InLayer D.toSeqDom (fun l ↦ C.toTorus (ℓ.Ω l)) n i (x.cast D.size_eq_N0)) :
    ℓ.toDomainSeq.toDomSeq.sc x = i := by
  obtain ⟨hi, hx'⟩ := (D.inLayer_toTorus_iff (Ω := ℓ.Ω) (Finset.mem_univ x)).1 hx
  have hn := ℓ.sc_le x
  unfold layerOf at hx'
  split_ifs at hx' with h
  · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.1 (Finset.mem_inter.1 hx').2
    refine le_antisymm ?_ (ℓ.le_sc_iff.2 h₁)
    by_contra h₃
    exact h₂ (ℓ.le_sc_iff.1 (by omega))
  · have h₁ := ℓ.le_sc_iff.2 (Finset.mem_inter.1 hx').2
    omega

private theorem gradU_D0_cast {n n' : ℕ} (e : n = n') (a : ℂ) (U : Config N n) (l : Form0 N n) (μ ν : Fin 4) (x : Site n) :
    gradU a (U.cast e) (D0 a (U.cast e) (Form0.castₗ e l)) (μ, ν) (x.cast e) = Dfw a U μ (Dfw a U ν l) x := by
  subst e
  rfl

/-- **The sizes of the interpolation** in the layers, as `lem:membership-twist` asks for them. -/
theorem Label.IsAnchorField.twistSize [NeZero N] {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) {U : Config N C.size} {β C₀ r₀ : ℝ} {l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size} (h : ℓ.IsAnchorField G U β C₀ r₀ l)
    {X : Site C.size → Matrix (Fin N) (Fin N) ℂ} {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hX : ∀ y ∈ ℓ.anchors, ‖X y‖ ≤ u (ℓ.toDomainSeq.toDomSeq.sc y)) (O : Finset (Site C.size)) :
    TwistSize (S := D.toSeqDom) (C.toTorus O) (fun i ↦ C.toTorus (ℓ.Ω i)) n (U.cast D.size_eq_N0) (Form0.castₗ D.size_eq_N0 (l X)) (fun i ↦ max 1 C₀ * u i) := by
  intro i x hx y _ hd
  obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
  have hi : ℓ.toDomainSeq.toDomSeq.sc x = i := Label.sc_eq_of_inLayer D hx
  rw [WalkFamilies.dist_ef_eq, dinf_cast, D.a0_toSeqDom, D.sp_toSeqDom, C.spacing_eq_pow_mul i] at hd
  have hxy : dinf x y ≤ C.L ^ i := by exact_mod_cast (le_of_mul_le_mul_right hd (C.spacing_pos 0))
  obtain ⟨h₁, h₂, h₃⟩ := h.size X (u i) x (hu i) (fun y hy hs ↦ (hX y hy).trans_eq (by rw [hs, hi])) y (by rw [hi]; exact hxy.trans (Nat.le_add_right _ _))
  have k₁ : u i ≤ max 1 C₀ * u i := le_mul_of_one_le_left (hu i) (le_max_left 1 C₀)
  have k₂ : C₀ * u i ≤ max 1 C₀ * u i := mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (hu i)
  rw [hi] at h₂ h₃
  rw [Form0.castₗ_apply_cast, D.sp_toSeqDom, D.aC_toSeqDom]
  refine ⟨h₁.trans k₁, fun ν _ ↦ ?_, fun μ ν _ ↦ ?_⟩
  · rw [D0_castₗ_apply_cast]
    exact (h₂ ν).trans k₂
  · rw [gradU_D0_cast]
    exact (h₃ μ ν).trans k₂

/-! ### The form of the transformed configuration -/

/-- **The form of the transformed configuration over the gauge field** `U` (Core, `lem:membership-twist`, `lem:product`), at a bond at which `W = e^{ia₀A}U`. -/
theorem twistedFirst_eq_neg_movedForm {m : ℕ} {a : ℝ} (ha : 0 < a) {U W : Config N m} {l : Form0 N m} {A : Form1 N m} {μ : Fin 4} {x : Site m} (hU : IsGField G U) (hW : W μ x = expU ((Complex.I * (a : ℂ)) • A μ x) * U μ x) (hA : a * ‖A μ x‖ ≤ 1 / 128)
    (hl : ‖l x‖ ≤ 1 / 128) (hl' : ‖l (x + unit m μ)‖ ≤ 1 / 128) (hT : a * ‖siteTwistForm (a : ℂ) U l μ x‖ ≤ 1 / 128) :
    twistedFirst a W l A μ x = -movedForm a (-siteTwistForm (a : ℂ) U l) (-AdF1 (fun z ↦ expU (Complex.I • l z)) A) μ x := by
  have hlog := Real.log_two_gt_d9
  have hn (Y : Matrix (Fin N) (Fin N) ℂ) : ‖(a : ℂ) • Y‖ = a * ‖Y‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hexp {Y : Matrix (Fin N) (Fin N) ℂ} (hY : ‖Y‖ ≤ 1 / 128) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (expU (Complex.I • Y)) Z‖ ≤ 2 * ‖Z‖ := by
    have h₁ := norm_Ad_exp_sub_le_of_le_one (X := Y) (hY.trans (by norm_num)) Z
    have h₂ := norm_add_le (Ad (expU (Complex.I • Y)) Z - Z) Z
    rw [sub_add_cancel] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hY (norm_nonneg Z)
    linarith only [h₁, h₂, h₃, norm_nonneg Z]
  have hAdU (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U μ x) Z‖ = ‖Z‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ (hU μ x)) Z
  have hAdW : ‖Ad (W μ x) (l (x + unit m μ))‖ ≤ 2 * ‖l (x + unit m μ)‖ := by
    rw [hW, Ad_mul, mul_smul]
    refine (hexp (by rw [hn]; exact hA) _).trans_eq ?_
    rw [hAdU]
  have hN : a * ‖Ad (expU (Complex.I • l x)) (A μ x)‖ ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_left (hexp hl (A μ x)) ha.le
    linarith only [h, hA]
  have e₁ := expU_twistField_mul (V := W) (lam := l) (μ := μ) (x := x) ha.ne' (by linarith only [hlog, hl, hl', hAdW])
  have e₂ := expU_twistField_mul (V := U) (lam := l) (μ := μ) (x := x) ha.ne' (by rw [hAdU]; linarith only [hlog, hl, hl'])
  have e₃ : siteTwistForm (a : ℂ) U l μ x = twistField a U l μ x := rfl
  have key : expU (Complex.I • ((a : ℂ) • twistField a W l μ x)) * expU (Complex.I • ((a : ℂ) • A μ x)) =
      expU (Complex.I • ((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x))) * expU (Complex.I • ((a : ℂ) • twistField a U l μ x)) := by
    have e₄ : expU (Complex.I • ((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x))) = expU (Complex.I • l x) * expU ((Complex.I * (a : ℂ)) • A μ x) * (expU (Complex.I • l x))⁻¹ := by
      rw [smul_smul, ← Ad_smul, RelativeAverage.expU_Ad]
    have e₅ : expU ((Complex.I * (a : ℂ)) • twistField a W l μ x) = expU (Complex.I • l x) * W μ x * (expU (Complex.I • l (x + unit m μ)))⁻¹ * (W μ x)⁻¹ := eq_mul_inv_of_mul_eq e₁
    have e₆ : expU ((Complex.I * (a : ℂ)) • twistField a U l μ x) = expU (Complex.I • l x) * U μ x * (expU (Complex.I • l (x + unit m μ)))⁻¹ * (U μ x)⁻¹ := eq_mul_inv_of_mul_eq e₂
    rw [e₄, smul_smul, smul_smul, smul_smul, e₅, e₆, hW]
    group
  have key' := congrArg Units.val key
  rw [Units.val_mul, Units.val_mul, expU_val, expU_val, expU_val, expU_val] at key'
  have e₇ : psi ((a : ℂ) • twistField a W l μ x) ((a : ℂ) • A μ x) = psi ((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x)) ((a : ℂ) • twistField a U l μ x) := by
    rw [psi_eq_Log, psi_eq_Log, key']
  have e₈ : psi ((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x)) ((a : ℂ) • twistField a U l μ x) = -psi (-((a : ℂ) • twistField a U l μ x)) (-((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x))) := by
    have h := psi_neg_right (Y := (a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x)) (Z := -((a : ℂ) • twistField a U l μ x)) (by rw [hn]; linarith only [hN]) (by rw [norm_neg, hn]; rw [e₃] at hT; linarith only [hT])
    rwa [neg_neg] at h
  have e₉ : movedForm a (-siteTwistForm (a : ℂ) U l) (-AdF1 (fun z ↦ expU (Complex.I • l z)) A) μ x = (a : ℂ)⁻¹ • psi (-((a : ℂ) • twistField a U l μ x)) (-((a : ℂ) • Ad (expU (Complex.I • l x)) (A μ x))) := by
    rw [← smul_neg, ← smul_neg]
    rfl
  rw [e₉, twistedFirst, movedForm_apply, e₇, e₈, smul_neg]

/-- **The Hölder bound of the transformed form** (Core, `lem:membership-twist`, `lem:product`): the number `h_i` in the layer `i` grows by a multiple of the bound `u_i` of the values at the anchors of the layer. -/
theorem Label.IsAnchorField.hasHolderBound_twistedFirst [NeZero N] {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) {U W : Config N C.size} {A : Form1 N C.size} {β C₀ r₀ : ℝ} {l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size}
    (H : ℓ.IsAnchorField G U β C₀ r₀ l) (hU : IsGField G U) (hβ : β ≤ 1) (hC₀ : 0 < C₀) {X : Site C.size → Matrix (Fin N) (Fin N) ℂ} {u h : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hu₀ : ∀ i ≤ n, u i ≤ r₀) (hu₁ : ∀ i ≤ n, max 1 C₀ * u i ≤ 1 / 256)
    (hX : ∀ y ∈ ℓ.anchors, ‖X y‖ ≤ u (ℓ.toDomainSeq.toDomSeq.sc y)) {O : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hΩ : Ω = fun i ↦ C.toTorus (ℓ.Ω i)) (hY : Y = C.toTorus O)
    (hW : EqOnBondsIn O W (expMul (C.spacing 0 : ℂ) A U)) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1 / 64)
    (hA : ∀ x ∈ O, ∀ y, d1 x y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x → (∀ κ ι, plaqCorners y κ ι ⊆ O) → unitNorm U A (C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) y ≤ 1 / 256)
    (hAh : HasHolderBound D.toSeqDom β Ω n Y h (U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A)) :
    HasHolderBound D.toSeqDom β Ω n Y (fun i ↦ h i + 22100 * (max 1 C₀ * u i)) (U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 (twistedFirst (C.spacing 0) W (l X) A)) := by
  classical
  rw [ZoneSetup.zoneReadCast (S := D.toSeqDom) D.size_eq_N0] at hAh ⊢
  intro i x hil μ ν z γ hall hne hd hγ
  have hb := fun jk : Fin 4 × Fin 4 ↦ hAh i x hil jk.1 jk.2 z γ hall hne hd hγ
  simp only [D.sp_toSeqDom, D.aC_toSeqDom] at hb ⊢
  have hsx : ℓ.toDomainSeq.toDomSeq.sc x = i := Label.sc_eq_of_inLayer D (by rw [hΩ] at hil; exact hil)
  have hin : i ≤ n := hil.le
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have ha : 0 < C.spacing i := C.spacing_pos i
  have ha₁ : C.spacing 0 ≤ C.spacing i := C.spacing_monotone (Nat.zero_le i)
  have hLi : (0 : ℝ) < (C.L : ℝ) ^ i := pow_pos (by exact_mod_cast C.L_pos) i
  have hcor (y : Site C.size) (hy : d1 x y ≤ d1 x z) (κ ι : Fin 4) : plaqCorners y κ ι ⊆ O := by
    have h₁ := hall y hy κ ι
    rw [hY] at h₁
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus O)).1 h₁
  have hxx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hxO : x ∈ O := (plaqCorners_subset_iff.1 (hcor x hxx μ ν)).1
  have hAn (y : Site C.size) (hy : d1 x y ≤ d1 x z) : unitNorm U A (C.spacing i) y ≤ 1 / 256 := by
    have h₁ := hA x hxO y (by rw [hsx]; exact hy.trans hd) (hcor y hy)
    rwa [hsx] at h₁
  -- the numbers
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max 1 C₀ * u i := ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ := hΛ ▸ mul_nonneg (zero_le_one.trans (le_max_left 1 C₀)) (hu i)
  have hΛ₁ : Λ ≤ 1 / 256 := hΛ ▸ hu₁ i hin
  have huΛ : u i ≤ Λ := hΛ ▸ le_mul_of_one_le_left (hu i) (le_max_left 1 C₀)
  have hCΛ : C₀ * u i ≤ Λ := hΛ ▸ mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (hu i)
  have hCu : 0 ≤ C₀ * u i := mul_nonneg hC₀.le (hu i)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ β := ⟨_, rfl⟩
  have hdq : C.spacing 0 * d1 x z / C.spacing i ≤ q := by
    rw [hq, C.spacing_eq_pow_mul i, mul_comm (C.spacing 0), mul_div_mul_right _ _ ha₀.ne']
    exact Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hLi).2 (by exact_mod_cast hd)) hβ
  have hq₀ : 0 ≤ q := hq ▸ Real.rpow_nonneg (by positivity) β
  have hAi : C.spacing i ^ 2 * gradIncrement U A x z γ ≤ h i * q := by
    rw [gradIncrement, ← le_div_iff₀' (sq_pos_of_pos ha)]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (hh i).1 hq₀) (sq_nonneg _))).2 fun jk ↦ (le_div_iff₀' (sq_pos_of_pos ha)).2 ?_
    rw [mul_comm (h i), hq]
    exact hb jk
  -- the values at the anchors of the layer `i` only
  obtain ⟨Xc, hXc⟩ : ∃ Xc : Site C.size → Matrix (Fin N) (Fin N) ℂ, ∀ y, Xc y = if ℓ.toDomainSeq.toDomSeq.sc y = i then X y else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ lc : Form0 N C.size, lc = l Xc := ⟨_, rfl⟩
  have hXi (y : Site C.size) (hy : y ∈ ℓ.anchors) : ‖Xc y‖ ≤ u i := by
    rw [hXc]
    split_ifs with h₁
    · exact (hX y hy).trans_eq (by rw [h₁])
    · rw [norm_zero]
      exact hu i
  have hbd (y : Site C.size) : ‖lc y‖ ≤ Λ ∧ (∀ κ : Fin 4, C.spacing i * ‖Dfw (C.spacing 0 : ℂ) U κ lc y‖ ≤ Λ) ∧ ∀ ι κ : Fin 4, C.spacing i ^ 2 * ‖Dfw (C.spacing 0 : ℂ) U ι (Dfw (C.spacing 0 : ℂ) U κ lc) y‖ ≤ Λ := by
    have hy₀ : dinf y y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc y + 2 := (dinf_self y).trans_le (Nat.zero_le _)
    rw [hlc]
    by_cases h₁ : ℓ.toDomainSeq.toDomSeq.sc y = i
    · obtain ⟨k₁, k₂, k₃⟩ := H.size Xc (u i) y (hu i) (fun y' hy' _ ↦ hXi y' hy') y hy₀
      rw [h₁] at k₂ k₃
      exact ⟨k₁.trans huΛ, fun κ ↦ (k₂ κ).trans hCΛ, fun ι κ ↦ (k₃ ι κ).trans hCΛ⟩
    · obtain ⟨k₁, k₂, k₃⟩ := H.size Xc 0 y le_rfl (fun y' _ hs ↦ by rw [hXc, hs, if_neg h₁, norm_zero]) y hy₀
      have hp : 0 < C.spacing (ℓ.toDomainSeq.toDomSeq.sc y) := C.spacing_pos _
      have e₁ (κ : Fin 4) : ‖Dfw (C.spacing 0 : ℂ) U κ (l Xc) y‖ = 0 := le_antisymm (by
        have h₂ := k₂ κ
        rw [mul_zero] at h₂
        exact nonpos_of_mul_nonpos_right h₂ hp) (norm_nonneg _)
      have e₂ (ι κ : Fin 4) : ‖Dfw (C.spacing 0 : ℂ) U ι (Dfw (C.spacing 0 : ℂ) U κ (l Xc)) y‖ = 0 := le_antisymm (by
        have h₂ := k₃ ι κ
        rw [mul_zero] at h₂
        exact nonpos_of_mul_nonpos_right h₂ (pow_pos hp 2)) (norm_nonneg _)
      exact ⟨k₁.trans hΛ₀, fun κ ↦ by rw [e₁, mul_zero]; exact hΛ₀, fun ι κ ↦ by rw [e₂, mul_zero]; exact hΛ₀⟩
  have hloc (w : Site C.size) (hw : dinf x w ≤ C.L ^ i + 2) : l X w = lc w := by
    have h₁ := (H.size (X - Xc) 0 x le_rfl (fun y _ hs ↦ by rw [Pi.sub_apply, hXc, if_pos (hs.trans hsx), sub_self, norm_zero]) w (by rw [hsx]; exact hw)).1
    rw [map_sub, Pi.sub_apply] at h₁
    rw [hlc]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h₁)
  -- the two factors
  obtain ⟨T, hT⟩ : ∃ T : Form1 N C.size, T = siteTwistForm (C.spacing 0 : ℂ) U lc := ⟨_, rfl⟩
  have hTb : IsLinkBound (S := C.toScales) U (C.spacing i) i β x T (2 * (C₀ * u i)) := by
    have h₁ := H.link Xc (u i) x (hu i) (hu₀ i hin) fun y hy _ ↦ hXi y hy
    rw [hsx] at h₁
    rw [hT, hlc]
    exact h₁
  obtain ⟨B, hB⟩ : ∃ B : Form1 N C.size, B = AdF1 (fun w ↦ expU (Complex.I • lc w)) A := ⟨_, rfl⟩
  have hBe : B = A + rotatedSub lc A := by
    rw [hB, rotatedSub]
    exact (add_sub_cancel A _).symm
  have hBn (y : Site C.size) (hy : d1 x y ≤ d1 x z) : unitNorm U B (C.spacing i) y ≤ 1 / 128 := by
    have k₁ : unitNorm U (A + rotatedSub lc A) (C.spacing i) y ≤ unitNorm U A (C.spacing i) y + unitNorm U (rotatedSub lc A) (C.spacing i) y := unitNorm_add_le ha.le
    have k₂ : unitNorm U (rotatedSub lc A) (C.spacing i) y ≤ 64 * Λ * unitNorm U A (C.spacing i) y := unitNorm_rotated_sub_le (S := C.toScales) ha₁ (hΛ₁.trans (by norm_num)) (hbd y).1 (hbd y).2.1
    have k₃ : 64 * Λ * unitNorm U A (C.spacing i) y ≤ 1 * unitNorm U A (C.spacing i) y := mul_le_mul_of_nonneg_right (by linarith only [hΛ₁]) (unitNorm_nonneg ha.le)
    rw [hBe]
    linarith only [k₁, k₂, k₃, hAn y hy]
  have hBi : C.spacing i ^ 2 * gradIncrement U B x z γ ≤ h i * q + 2 * (Λ * q) := by
    have k₁ : gradIncrement U (A + rotatedSub lc A) x z γ ≤ gradIncrement U A x z γ + gradIncrement U (rotatedSub lc A) x z γ := gradIncrement_add_le
    have k₂ : C.spacing i ^ 2 * gradIncrement U (rotatedSub lc A) x z γ ≤ 64 * Λ * (C.spacing i ^ 2 * gradIncrement U A x z γ) + 160 * Λ * (1 / 256) * (C.spacing 0 * d1 x z / C.spacing i) :=
      sq_mul_gradIncrement_rotated_sub_le (S := C.toScales) hU ha₁ (hΛ₁.trans (by norm_num)) hγ (fun y ↦ (hbd y).1) (fun κ y ↦ (hbd y).2.1 κ) (fun ι κ y ↦ (hbd y).2.2 ι κ) hAn
    have k₃ := mul_le_mul_of_nonneg_left k₁ (sq_nonneg (C.spacing i))
    have k₄ : 64 * Λ * (C.spacing i ^ 2 * gradIncrement U A x z γ) ≤ 64 * Λ * (1 / 64 * q) := mul_le_mul_of_nonneg_left (hAi.trans (mul_le_mul_of_nonneg_right (hh i).2 hq₀)) (by positivity)
    have k₅ : 160 * Λ * (1 / 256) * (C.spacing 0 * d1 x z / C.spacing i) ≤ 160 * Λ * (1 / 256) * q := mul_le_mul_of_nonneg_left hdq (by positivity)
    have k₆ : 0 ≤ Λ * q := mul_nonneg hΛ₀ hq₀
    rw [hBe]
    linarith only [k₂, k₃, k₄, k₅, k₆, hAi]
  have hΛq : 0 ≤ Λ * q := mul_nonneg hΛ₀ hq₀
  have hΛq' : Λ * q ≤ 1 / 256 * q := mul_le_mul_of_nonneg_right hΛ₁ hq₀
  have hhq : h i * q ≤ 1 / 64 * q := mul_le_mul_of_nonneg_right (hh i).2 hq₀
  have hTn (y : Site C.size) (hy : d1 x y ≤ d1 x z) : unitNorm U T (C.spacing i) y ≤ 2 * (C₀ * u i) := hTb.1 y (hy.trans hd)
  have hTi : C.spacing i ^ 2 * gradIncrement U T x z γ ≤ 2 * (C₀ * u i) * q := by
    rw [pow_two, hq]
    exact hTb.2 z hd γ hγ
  obtain ⟨P, hP⟩ : ∃ P : Form1 N C.size, P = movedForm (C.spacing 0) (-T) (-B) := ⟨_, rfl⟩
  have hPi : C.spacing i ^ 2 * gradIncrement U (P - -B) x z γ ≤ 11000 * (2 * (C₀ * u i) * q) := by
    rw [hP]
    refine sq_mul_gradIncrement_movedForm_sub_right_le (S := C.toScales) (X := -T) (Y := -B) (q := 2 * (C₀ * u i)) (ω := q) hU ha₁ hγ (by positivity) (by linarith only [hCΛ, hΛ₁]) (fun y hy ↦ unitNorm_neg.trans_le (hTn y hy)) (fun y hy ↦ unitNorm_neg.trans_le (hBn y hy)) hdq ?_ ?_
    · rw [gradIncrement_neg]
      exact hTi
    · rw [gradIncrement_neg]
      linarith only [hBi, hhq, hΛq', hq₀]
  have key : C.spacing i ^ 2 * gradIncrement U (-P) x z γ ≤ (h i + 22100 * (max 1 C₀ * u i)) * q := by
    have e : -P = -(P - -B) + B := by abel
    have k₁ : gradIncrement U (-(P - -B) + B) x z γ ≤ gradIncrement U (-(P - -B)) x z γ + gradIncrement U B x z γ := gradIncrement_add_le
    rw [gradIncrement_neg] at k₁
    have k₂ := mul_le_mul_of_nonneg_left k₁ (sq_nonneg (C.spacing i))
    have k₃ : C₀ * u i * q ≤ Λ * q := mul_le_mul_of_nonneg_right hCΛ hq₀
    rw [e, ← hΛ]
    linarith only [k₂, k₃, hPi, hBi, hΛq]
  -- the form near the two sites
  have hbond (y w : Site C.size) (hy : d1 x y ≤ d1 x z) (hw : w = y ∨ ∃ ι : Fin 4, w = y + unit _ ι) (κ : Fin 4) : twistedFirst (C.spacing 0) W (l X) A κ w = (-P) κ w := by
    have hc := hcor y hy
    have hyx : dinf x y ≤ C.L ^ i := (dinf_le_d1 x y).trans (hy.trans hd)
    have h₁ : dinf x w ≤ C.L ^ i + 1 ∧ (κ, w) ∈ bondsIn O ∧ C.spacing i * ‖A κ w‖ ≤ 1 / 256 ∧ C.spacing i * ‖T κ w‖ ≤ 2 * (C₀ * u i) := by
      rcases hw with rfl | ⟨ι, rfl⟩
      · obtain ⟨c₁, c₂, -, -⟩ := plaqCorners_subset_iff.1 (hc κ κ)
        exact ⟨hyx.trans (Nat.le_succ _), mem_bondsIn.2 ⟨c₁, c₂⟩, (mul_norm_le_unitNorm (U := U) (c := A) (x := w) ha.le κ).trans (hAn w hy), (mul_norm_le_unitNorm (U := U) (c := T) (x := w) ha.le κ).trans (hTn w hy)⟩
      · obtain ⟨-, c₂, -, c₄⟩ := plaqCorners_subset_iff.1 (hc ι κ)
        exact ⟨(dinf_triangle x y _).trans (Nat.add_le_add hyx ((dinf_comm _ _).trans_le (dinf_add_unit y ι))), mem_bondsIn.2 ⟨c₂, c₄⟩, (mul_norm_add_unit_le (S := C.toScales) (c := A) hU ha₁ ι κ).trans (hAn y hy), (mul_norm_add_unit_le (S := C.toScales) (c := T) hU ha₁ ι κ).trans (hTn y hy)⟩
    obtain ⟨d₁, d₂, d₃, d₄⟩ := h₁
    have e₁ : l X w = lc w := hloc w (d₁.trans (Nat.le_succ _))
    have e₂ : l X (w + unit _ κ) = lc (w + unit _ κ) := hloc (w + unit _ κ) (by
      have h₁ := dinf_triangle x w (w + unit _ κ)
      have h₂ := dinf_comm w (w + unit _ κ)
      have h₃ := dinf_add_unit w κ
      omega)
    have e₃ : twistedFirst (C.spacing 0) W (l X) A κ w = twistedFirst (C.spacing 0) W lc A κ w := by
      rw [twistedFirst, twistedFirst, movedForm_apply, movedForm_apply, twistField, twistField, e₁, e₂]
    have small {Z : Matrix (Fin N) (Fin N) ℂ} {r : ℝ} (hZ : C.spacing i * ‖Z‖ ≤ r) : C.spacing 0 * ‖Z‖ ≤ r := (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg Z)).trans hZ
    rw [e₃, hP, hT, hB]
    refine twistedFirst_eq_neg_movedForm (G := G) ha₀ hU (hW (κ, w) d₂) ((small d₃).trans (by norm_num)) ((hbd w).1.trans (hΛ₁.trans (by norm_num))) ((hbd _).1.trans (hΛ₁.trans (by norm_num))) ?_
    rw [← hT]
    exact (small d₄).trans (by linarith only [hCΛ, hΛ₁])
  have hstar : gradIncrement U (twistedFirst (C.spacing 0) W (l X) A) x z γ = gradIncrement U (-P) x z γ :=
    gradIncrement_congr_star (S := C.toScales) (fun κ ↦ hbond x x hxx (.inl rfl) κ) (fun κ ι ↦ hbond x _ hxx (.inr ⟨ι, rfl⟩) κ) (fun κ ↦ hbond z z le_rfl (.inl rfl) κ) fun κ ι ↦ hbond z _ le_rfl (.inr ⟨ι, rfl⟩) κ
  rw [← hstar, mul_comm (h i + _), hq] at key
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun jk ↦ Ad (U.hol γ) (gradU (C.spacing 0 : ℂ) U (twistedFirst (C.spacing 0) W (l X) A) jk z) - gradU (C.spacing 0 : ℂ) U (twistedFirst (C.spacing 0) W (l X) A) jk x) (μ, ν)) (sq_nonneg _)).trans key

end CoreLean.WilsonLoop

end
