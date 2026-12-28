module

public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.TwistBounds
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The field of a complex gauge transformation

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:membership-twist`(i): for a configuration
`𝐔 = e^{ia₀A'}U` and a complex gauge transformation `s = e^{iλ}`, the transform is
`𝐔^s = e^{ia₀𝐀}𝐔` with the field `𝐀 = a₀⁻¹ Φ(λ(x), δ(b))` at the bond `b = (x, x')`,
`Φ(X, δ) = Ψ(X, -X + δ)` and `-λ(x) + δ(b) = -Ad_{𝐔(b)} λ(x')`, and `𝐀` and its covariant
differences are bounded by those of `λ`.

## Main definitions

* `IsFieldOfSizeOn S U X T i ρ A`: `a_i ‖A‖ ≤ ρ` and `a_i² ‖∇_U A‖ ≤ ρ` at the bonds and the
  plaquettes of `X` based at the sites of `T`: (E3) of `def:evaluation-pairs` on one layer `T`.
* `IsTwistOfSize S U X T i μ lam`: the bounds `eq:twist-size` of `λ` near the part `T` of a layer,
  from the predicate `HasTwistBoundsOn`.
* `twistField a 𝐔 lam`: the field `𝐀`.

## Main statements

* `expU_twistField_mul`: `e^{ia𝐀}𝐔 = 𝐔^s`.
* `spacing_mul_norm_twistField_le`, `isFieldOfSizeOn_twistField`: `a_i ‖𝐀‖ ≤ 4 μ` and
  `a_i² ‖∇_U 𝐀‖ ≤ 17 μ`.
* `isFieldOfSizeOn_movedForm_twistField`: the form `A''` with `𝐔^s = e^{ia₀A''}U` exceeds the
  bounds of `A'` by at most `169 μ`.
* `twistField_mem_lieC`, `twistField_mem_lie`: the values in `𝔤^c`, and in `𝔤` for real data.
* `analyticAt_twistField_of_analyticAt`, `analyticAt_twistField`: the holomorphy in `λ` and `𝐔`, and
  in `λ` and `A'`.

## Implementation notes

The distance in `eq:twist-size` is that of `|·|₁`, the length of the paths of the Hölder numbers, so
that the condition is asked at fewer sites than with `|·|_∞`.

## References

* Core `lem:membership-twist`, `eq:twist-size`, `eq:twist-function`, `def:evaluation-pairs`(E3).
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The sizes on a layer -/

/-- **The size of a `1`-form at scale `i` on a part `T` of `X`** (Core `def:evaluation-pairs`(E3)
for one layer `T = X_i`): `a_i ‖A‖ ≤ ρ` at the bonds of `X` which begin in `T` and
`a_i² ‖∇_U A‖ ≤ ρ` at the plaquettes of `X` based in `T`.  For `T = X` it is `IsFieldOfSize`. -/
structure IsFieldOfSizeOn (S : Scales) (U : Config N S.size) (X T : Finset (Site S.size)) (i : ℕ)
    (ρ : ℝ) (A : Form1 N S.size) : Prop where
  /-- `a_i ‖A‖ ≤ ρ` at the bonds of `X` which begin in `T`. -/
  A_le : ∀ b ∈ bondsIn X, b.2 ∈ T → S.spacing i * ‖A b.1 b.2‖ ≤ ρ
  /-- `a_i² ‖∇_U A‖ ≤ ρ` at the plaquettes of `X` based in `T`. -/
  grad_le : ∀ x ∈ T, ∀ μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ ρ

theorem isFieldOfSizeOn_self_iff {S : Scales} {U : Config N S.size} {X : Finset (Site S.size)}
    {i : ℕ} {ρ : ℝ} {A : Form1 N S.size} :
    IsFieldOfSizeOn S U X X i ρ A ↔ IsFieldOfSize S U X i ρ A :=
  ⟨fun h ↦ ⟨fun b hb ↦ h.A_le b hb (mem_bondsIn.1 hb).1,
    fun x μ ν hx ↦ h.grad_le x (hx (mem_plaqCorners_self x μ ν)) μ ν hx⟩,
    fun h ↦ ⟨fun b hb _ ↦ h.A_le b hb, fun x _ μ ν hx ↦ h.grad_le x μ ν hx⟩⟩

/-- The size weakens as the bound grows. -/
theorem IsFieldOfSizeOn.mono_const {S : Scales} {U : Config N S.size} {X T : Finset (Site S.size)}
    {i : ℕ} {ρ ρ' : ℝ} {A : Form1 N S.size} (h : IsFieldOfSizeOn S U X T i ρ A) (hρ : ρ ≤ ρ') :
    IsFieldOfSizeOn S U X T i ρ' A :=
  ⟨fun b hb hT ↦ (h.A_le b hb hT).trans hρ, fun x hx μ ν hp ↦ (h.grad_le x hx μ ν hp).trans hρ⟩

/-- The size on a smaller part. -/
theorem IsFieldOfSizeOn.mono_set {S : Scales} {U : Config N S.size} {X T T' : Finset (Site S.size)}
    {i : ℕ} {ρ : ℝ} {A : Form1 N S.size} (h : IsFieldOfSizeOn S U X T i ρ A) (hT : T' ⊆ T) :
    IsFieldOfSizeOn S U X T' i ρ A :=
  ⟨fun b hb hx ↦ h.A_le b hb (hT hx), fun x hx ↦ h.grad_le x (hT hx)⟩

/-- The size is local in the first site: it holds on `T` if each site of `T` lies in a set on which
it holds. -/
theorem IsFieldOfSizeOn.of_forall_mem {S : Scales} {U : Config N S.size}
    {X T : Finset (Site S.size)} {i : ℕ} {ρ : ℝ} {A : Form1 N S.size}
    (h : ∀ x ∈ T, ∃ T', x ∈ T' ∧ IsFieldOfSizeOn S U X T' i ρ A) : IsFieldOfSizeOn S U X T i ρ A :=
  ⟨fun b hb hx ↦ let ⟨_, hx', h'⟩ := h b.2 hx; h'.A_le b hb hx',
    fun x hx ↦ let ⟨_, hx', h'⟩ := h x hx; h'.grad_le x hx'⟩

/-- **The size of a `0`-form with its first and second differences near a part `T` of a layer**
(Core `eq:twist-size`): `‖λ(x)‖`, `a_i ‖(D_U λ)(b)‖` and `a_i² ‖(∇_U D_U λ)(x)‖` are at most `μ` at
the sites of `X` within the distance `a_i` of a site of `T` and at the bonds and plaquettes of `X`
which begin there.  The Core's condition is
`HasTwistBoundsOn a₀ a_i U X {x | x ∈ X ∧ ∃ y ∈ T, |y - x|₁ ≤ L^i} μ μ λ`, which implies this one
(`IsTwistOfSize.of_hasTwistBoundsOn`): here the bonds and plaquettes are those whose sites lie all
within `max a_i 2a₀` of `T`, so that `μ = 0` is possible as soon as `λ` vanishes at these sites
(`IsTwistOfSize.zero`). -/
def IsTwistOfSize (S : Scales) (U : Config N S.size) (X T : Finset (Site S.size)) (i : ℕ)
    (μ : ℝ) (lam : Form0 N S.size) : Prop :=
  HasTwistBoundsOn (S.spacing 0) (S.spacing i) U
    (X.filter fun x ↦ ∃ y ∈ T, d1 y x ≤ max (S.L ^ i) 2) {x | x ∈ X ∧ ∃ y ∈ T, d1 y x ≤ S.L ^ i}
    μ μ lam

namespace IsTwistOfSize

variable {S : Scales} {U : Config N S.size} {X T T' : Finset (Site S.size)} {i : ℕ} {μ : ℝ}
  {lam : Form0 N S.size}

/-- The condition `eq:twist-size` of the Core. -/
theorem of_hasTwistBoundsOn (h : HasTwistBoundsOn (S.spacing 0) (S.spacing i) U X
    {x | x ∈ X ∧ ∃ y ∈ T, d1 y x ≤ S.L ^ i} μ μ lam) : IsTwistOfSize S U X T i μ lam :=
  h.mono (filter_subset _ _) subset_rfl

/-- The condition on a smaller part. -/
theorem mono_set (h : IsTwistOfSize S U X T i μ lam) (hT : T' ⊆ T) :
    IsTwistOfSize S U X T' i μ lam :=
  h.mono (monotone_filter_right _ fun _ _ ⟨y, hy, hd⟩ ↦ ⟨y, hT hy, hd⟩)
    fun _ ⟨hx, y, hy, hd⟩ ↦ ⟨hx, y, hT hy, hd⟩

/-- A form which vanishes within `max a_i 2a₀` of `T` has the size zero. -/
theorem zero (h : ∀ x ∈ X, (∃ y ∈ T, d1 y x ≤ max (S.L ^ i) 2) → lam x = 0) :
    IsTwistOfSize S U X T i 0 lam := by
  have h' {x : Site S.size} (hx : x ∈ X.filter fun x ↦ ∃ y ∈ T, d1 y x ≤ max (S.L ^ i) 2) :
      lam x = 0 := h x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  refine ⟨fun x ⟨hx, y, hy, hd⟩ ↦ ?_, fun b hb _ ↦ ?_, fun x _ κ ν hp ↦ ?_⟩
  · rw [h x hx ⟨y, hy, hd.trans (le_max_left _ _)⟩, norm_zero]
  · obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
    simp [D0, Dfw, h' h1, h' h2, Ad]
  · obtain ⟨h1, h2, h3, h4⟩ := plaqCorners_subset_iff.1 hp
    simp [D0, Dfw, h' h1, h' h2, h' h3, h' h4, Ad]

/-- `‖λ(x)‖ ≤ μ` at the sites of `X` within `a_i` of `T`. -/
theorem norm_le (h : IsTwistOfSize S U X T i μ lam) {x : Site S.size} (hx : x ∈ X)
    (hd : ∃ y ∈ T, d1 y x ≤ S.L ^ i) : ‖lam x‖ ≤ μ :=
  HasTwistBoundsOn.norm_le h x ⟨hx, hd⟩

/-- `‖λ(x)‖ ≤ μ` at the sites of `T` in `X`. -/
theorem norm_le_self (h : IsTwistOfSize S U X T i μ lam) {x : Site S.size} (hx : x ∈ X)
    (hxT : x ∈ T) : ‖lam x‖ ≤ μ :=
  h.norm_le hx ⟨x, hxT, by simp [Transports.d1_self]⟩

/-- `a_i ‖(D_U λ)(b)‖ ≤ μ` at the bonds of `X` which begin within `a_i` of a site `y` of `T` and end
within `max a_i 2a₀` of `y`. -/
theorem mul_norm_D0_le (h : IsTwistOfSize S U X T i μ lam) {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn X) {y : Site S.size} (hy : y ∈ T) (hd : d1 y b.2 ≤ S.L ^ i)
    (hd' : d1 y (b.2 + unit _ b.1) ≤ max (S.L ^ i) 2) :
    S.spacing i * ‖D0 (S.spacing 0 : ℂ) U lam b.1 b.2‖ ≤ μ :=
  have ⟨h1, h2⟩ := mem_bondsIn.1 hb
  HasTwistBoundsOn.mul_norm_D0_le h b (mem_bondsIn.2
    ⟨mem_filter.2 ⟨h1, y, hy, hd.trans (le_max_left _ _)⟩, mem_filter.2 ⟨h2, y, hy, hd'⟩⟩)
    ⟨h1, y, hy, hd⟩

/-- `a_i ‖(D_U λ)(b)‖ ≤ μ` at the bonds of `X` which begin in `T`. -/
theorem mul_norm_D0_le_self (h : IsTwistOfSize S U X T i μ lam) {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn X) (hbT : b.2 ∈ T) :
    S.spacing i * ‖D0 (S.spacing 0 : ℂ) U lam b.1 b.2‖ ≤ μ :=
  h.mul_norm_D0_le hb hbT (by simp [Transports.d1_self])
    ((WalkLocal.d1_add_unit_le _ _).trans (one_le_two.trans (le_max_right _ _)))

/-- `a_i² ‖(∇_U D_U λ)(x)‖ ≤ μ` at the plaquettes of `X` based in `T`. -/
theorem mul_norm_grad_le_self (h : IsTwistOfSize S U X T i μ lam) {x : Site S.size} (hx : x ∈ T)
    {κ ν : Fin 4} (hp : plaqCorners x κ ν ⊆ X) :
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U κ (D0 (S.spacing 0 : ℂ) U lam ν) x‖ ≤ μ := by
  have h1 (κ : Fin 4) := WalkLocal.d1_add_unit_le x κ
  have h2 : d1 x (x + unit _ κ + unit _ ν) ≤ 2 :=
    (Transports.d1_triangle x (x + unit _ κ) _).trans (add_le_add (h1 κ)
      (WalkLocal.d1_add_unit_le _ _))
  have h0 : d1 x x = 0 := by simp [Transports.d1_self]
  obtain ⟨p1, p2, p3, p4⟩ := plaqCorners_subset_iff.1 hp
  have near {z : Site S.size} (hz : z ∈ X) (hd : d1 x z ≤ 2) :
      z ∈ X.filter fun x ↦ ∃ y ∈ T, d1 y x ≤ max (S.L ^ i) 2 :=
    mem_filter.2 ⟨hz, x, hx, hd.trans (le_max_right _ _)⟩
  exact HasTwistBoundsOn.mul_norm_grad_le h x ⟨p1, x, hx, by omega⟩ κ ν (plaqCorners_subset_iff.2
    ⟨near p1 (by omega), near p2 ((h1 κ).trans one_le_two), near p3 ((h1 ν).trans one_le_two),
      near p4 h2⟩)

end IsTwistOfSize

/-! ### The field of the twist -/

/-- **The field `𝐀` of the transform by `s = e^{iλ}`** (Core `lem:membership-twist`(i)):
`a 𝐀(b) = Ψ(λ(x), -Ad_{𝐔(b)} λ(x'))` at the bond `b = (x, x')`, so that `e^{ia𝐀} 𝐔 = 𝐔^s`
(`expU_twistField_mul`).  With `δ(b) = λ(x) - Ad_{𝐔(b)} λ(x')` it is `a⁻¹ Φ(λ(x), δ(b))`. -/
def twistField {n : ℕ} (a : ℝ) (V : Config N n) (lam : Form0 N n) : Form1 N n :=
  fun μ x ↦ (a : ℂ)⁻¹ • psi (lam x) (-Ad (V μ x) (lam (x + unit n μ)))

section Algebra

variable {n : ℕ} {a : ℝ} {V U : Config N n} {lam : Form0 N n} {μ : Fin 4} {x : Site n}

/-- The field `𝐀` of the transform by `e^{iλ}` vanishes at a bond at whose ends `λ` vanishes. -/
theorem twistField_eq_zero (hx : lam x = 0) (hx' : lam (x + unit n μ) = 0) :
    twistField a V lam μ x = 0 := by
  simp [twistField, hx, hx', Ad, psi_zero_right]

theorem ofReal_smul_twistField (ha : a ≠ 0) (V : Config N n) (lam : Form0 N n) (μ : Fin 4)
    (x : Site n) :
    (a : ℂ) • twistField a V lam μ x = psi (lam x) (-Ad (V μ x) (lam (x + unit n μ))) := by
  rw [twistField, smul_smul, mul_inv_cancel₀ (by exact_mod_cast ha), one_smul]

/-- **`e^{ia𝐀} 𝐔 = 𝐔^s`** with `s = e^{iλ}`, at a bond. -/
theorem expU_twistField_mul (ha : a ≠ 0)
    (h : ‖lam x‖ + ‖Ad (V μ x) (lam (x + unit n μ))‖ < Real.log 2) :
    expU ((I * a) • twistField a V lam μ x) * V μ x =
      expU (I • lam x) * V μ x * (expU (I • lam (x + unit n μ)))⁻¹ := by
  rw [mul_smul, ofReal_smul_twistField ha, ← LatticeKappa.expU_mul_expU (by rwa [norm_neg]),
    smul_neg, ← expU_inv, ← Ad_smul, ← expU_conj]
  group

/-- `𝐀` has its values in `𝔤^c` if `λ` has, at a bond with `Ad_{𝐔} λ(x')` in `𝔤^c`. -/
theorem twistField_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (hx : lam x ∈ G.lieC)
    (hx' : Ad (V μ x) (lam (x + unit n μ)) ∈ G.lieC)
    (h : ‖lam x‖ + ‖Ad (V μ x) (lam (x + unit n μ))‖ < 1 / 10) :
    twistField a V lam μ x ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _
    (psi_mem hG hx ((GaugeGroup.lieCSubmodule hG).neg_mem hx') (by rwa [norm_neg]))

/-- `𝐀` has its values in `𝔤` if `λ` has and `𝐔` has its value at the bond in `G`. -/
theorem twistField_mem_lie {G : GaugeGroup N} (hG : G.LieInput) (hV : V μ x ∈ G.carrier)
    (hx : lam x ∈ G.lie) (hx' : lam (x + unit n μ) ∈ G.lie)
    (h : ‖lam x‖ + ‖Ad (V μ x) (lam (x + unit n μ))‖ < 1 / 10) :
    twistField a V lam μ x ∈ G.lie := by
  rw [twistField, ← ofReal_inv]
  exact G.smul_mem_lie (psi_mem_lie_of_lieInput hG hx (G.neg_mem_lie (G.Ad_mem_lie hV hx'))
    (by rwa [norm_neg])) _

/-- **`𝐀` is a holomorphic function of `λ` and `𝐔`** (Core `lem:membership-twist`(i)): for families
`λ_t` and `𝐔_t` whose values at the ends of the bond and at the bond are analytic at `t₀`, the field
of the transform of `𝐔_t` is analytic at `t₀`. -/
theorem analyticAt_twistField_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → Form0 N n} {V : E → Config N n} {t₀ : E} (hx : AnalyticAt ℂ (fun t ↦ lam t x) t₀)
    (hx' : AnalyticAt ℂ (fun t ↦ lam t (x + unit n μ)) t₀)
    (hV : AnalyticAt ℂ (fun t ↦ (V t μ x : Mat)) t₀)
    (h : ‖lam t₀ x‖ + ‖Ad (V t₀ μ x) (lam t₀ (x + unit n μ))‖ < Real.log 2) :
    AnalyticAt ℂ (fun t ↦ twistField a (V t) (lam t) μ x) t₀ := by
  have hAd : AnalyticAt ℂ (fun t ↦ -Ad (V t μ x) (lam t (x + unit n μ))) t₀ :=
    (SFBounds.Ad_analyticAt hV hx').neg
  exact ((analyticOnNhd_psi _ (by rwa [Set.mem_ofPred_eq, norm_neg])).comp₂ hx hAd).fun_const_smul

/-- **`𝐀` is a holomorphic function of `λ` and `A'`** (Core `lem:membership-twist`(i)): for families
`λ_t` and `A'_t` whose values at the ends of the bond and at the bond are analytic at `t₀`, the
field of the transform of `𝐔_t = e^{iaA'_t} U` is analytic at `t₀`. -/
theorem analyticAt_twistField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → Form0 N n} {A' : E → Form1 N n} {t₀ : E}
    (hx : AnalyticAt ℂ (fun t ↦ lam t x) t₀)
    (hx' : AnalyticAt ℂ (fun t ↦ lam t (x + unit n μ)) t₀)
    (hA : AnalyticAt ℂ (fun t ↦ A' t μ x) t₀)
    (h : ‖lam t₀ x‖ + ‖Ad (expMul (a : ℂ) (A' t₀) U μ x) (lam t₀ (x + unit n μ))‖ < Real.log 2) :
    AnalyticAt ℂ (fun t ↦ twistField a (expMul (a : ℂ) (A' t) U) (lam t) μ x) t₀ :=
  analyticAt_twistField_of_analyticAt hx hx' (((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
    (hA.fun_const_smul (c := I * a))).fun_mul analyticAt_const) h

end Algebra

/-! ### The bounds -/

section Bounds

variable {S : Scales} {G : GaugeGroup N} {U V : Config N S.size} {X T : Finset (Site S.size)}
  {i : ℕ} {f m : ℝ} {A' : Form1 N S.size} {lam : Form0 N S.size}

/-- The corner of a plaquette opposite to its base point is within two bonds of it. -/
private theorem d1_add_two_le (x : Site S.size) (μ ν : Fin 4) (i : ℕ) :
    d1 x (x + unit _ μ + unit _ ν) ≤ max (S.L ^ i) 2 :=
  ((Transports.d1_triangle x (x + unit _ μ) _).trans (add_le_add (WalkLocal.d1_add_unit_le _ _)
    (WalkLocal.d1_add_unit_le _ _))).trans (le_max_right _ _)

/-- The transport of the difference of a field on the sites. -/
theorem Ad_sub_eq_smul_Dfw {n : ℕ} {a : ℝ} (ha : a ≠ 0) (U : Config N n) (l : Form0 N n)
    (μ : Fin 4) (x : Site n) :
    Ad (U μ x) (l (x + unit n μ)) - l x = (a : ℂ) • Dfw (a : ℂ) U μ l x := by
  rw [Dfw, smul_smul, mul_inv_cancel₀ (by exact_mod_cast ha), one_smul]

/-- **The field at one bond**: `a₀ ‖𝐀(b)‖ ≤ 4 (a₀/a_i) μ`, if `‖λ‖` and `a_i ‖D_U λ‖` are at most
`μ` at the bond and `a₀ ‖A'(b)‖ ≤ (a₀/a_i) / 32`. -/
theorem spacing_zero_mul_norm_twistField_le {b : Fin 4 × Site S.size}
    (hV : V b.1 b.2 = expU ((I * S.spacing 0) • A' b.1 b.2) * U b.1 b.2) (hm : m ≤ 1 / 128)
    (hx : ‖lam b.2‖ ≤ m) (hD : S.spacing i * ‖D0 (S.spacing 0 : ℂ) U lam b.1 b.2‖ ≤ m)
    (hA : S.spacing i * ‖A' b.1 b.2‖ ≤ 1 / 32) :
    S.spacing 0 * ‖twistField (S.spacing 0) V lam b.1 b.2‖ ≤
        4 * (S.spacing 0 / S.spacing i * m) ∧
      ‖Ad (V b.1 b.2) (lam (b.2 + unit _ b.1))‖ ≤ 1 / 48 := by
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  have hq : S.spacing 0 / S.spacing i ≤ 1 :=
    (div_le_one hi).2 (S.spacing_monotone (Nat.zero_le i))
  have hP : ‖Ad (U b.1 b.2) (lam (b.2 + unit _ b.1)) - lam b.2‖ ≤
      S.spacing 0 / S.spacing i * m := by
    rw [Ad_sub_eq_smul_Dfw h0.ne', norm_smul, norm_real, Real.norm_of_nonneg h0.le,
      div_mul_eq_mul_div, le_div_iff₀ hi]
    have := mul_le_mul_of_nonneg_left hD h0.le
    rw [D0] at this
    linarith
  have hY : ‖(S.spacing 0 : ℂ) • A' b.1 b.2‖ ≤ S.spacing 0 / S.spacing i / 32 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg h0.le, div_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hA h0.le
    linarith
  have e : Ad (V b.1 b.2) (lam (b.2 + unit _ b.1)) =
      Ad (expU (I • (S.spacing 0 : ℂ) • A' b.1 b.2))
        (Ad (U b.1 b.2) (lam (b.2 + unit _ b.1))) := by rw [hV, Ad_mul, mul_smul]
  refine ⟨?_, by rw [e]; exact norm_Ad_expU_le_of_le hq hm hx hP hY⟩
  calc _ = ‖(S.spacing 0 : ℂ) • twistField (S.spacing 0) V lam b.1 b.2‖ := by
        rw [norm_smul, norm_real, Real.norm_of_nonneg h0.le]
    _ ≤ _ := by
        rw [ofReal_smul_twistField h0.ne', e]
        exact norm_psi_twist_le hq hm hx hP hY

/-- The bound of a field at the second bond of a plaquette based in `T`: `a_i ‖A(b')‖ ≤ 2 ρ` for the
translate `b'` of `b` by one bond, from the first difference. -/
theorem IsFieldOfSizeOn.neighbour_le (hU : LatticeKappa.IsGField G U) {ρ : ℝ}
    {A : Form1 N S.size} (hA : IsFieldOfSizeOn S U X T i ρ A) {x : Site S.size} (hx : x ∈ T)
    {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) :
    S.spacing i * ‖A ν (x + unit _ μ)‖ ≤ 2 * ρ := by
  obtain ⟨hx₀, -, hxν, -⟩ := plaqCorners_subset_iff.1 hp
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  have h1 := hA.A_le (ν, x) (mem_bondsIn.2 ⟨hx₀, hxν⟩) hx
  have h2 := hA.grad_le x hx μ ν hp
  have h3 := norm_le_insert' (Ad (U μ x) (A ν (x + unit _ μ))) (A ν x)
  rw [Ad_sub_eq_smul_Dfw h0.ne', norm_smul, norm_real, Real.norm_of_nonneg h0.le,
    GaugeGroup.opNorm_Ad (hU μ x)] at h3
  have h4 : S.spacing i * (S.spacing 0 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖) ≤
      S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ := by
    rw [sq, mul_assoc]
    gcongr
    exact S.spacing_monotone (Nat.zero_le i)
  linarith [mul_le_mul_of_nonneg_left h3 hi.le]

/-- **The differences of the field of a twist** (Core `lem:membership-twist`(i)):
`a_i² ‖∇_U 𝐀‖ ≤ 17 μ` at the plaquettes of `X` based in `T`, if the bounds of `λ` are those of
`eq:twist-size` and the numbers of (E3) for `A'` are at most `1/64`. -/
theorem sq_mul_norm_Dfw_twistField_le (hU : LatticeKappa.IsGField G U)
    (hV : ∀ b ∈ bondsIn X, V b.1 b.2 = expU ((I * S.spacing 0) • A' b.1 b.2) * U b.1 b.2)
    (hA : IsFieldOfSizeOn S U X T i f A') (hf : f ≤ 1 / 64) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) {x : Site S.size} (hx : x ∈ T) {μ ν : Fin 4}
    (hp : plaqCorners x μ ν ⊆ X) :
    S.spacing i ^ 2 *
      ‖Dfw (S.spacing 0 : ℂ) U μ (twistField (S.spacing 0) V lam ν) x‖ ≤ 17 * m := by
  obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  have hq : S.spacing 0 / S.spacing i ≤ 1 :=
    (div_le_one hi).2 (S.spacing_monotone (Nat.zero_le i))
  have hb : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
  have hb' : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
  have near : d1 x (x + unit _ μ) ≤ S.L ^ i :=
    (WalkLocal.d1_add_unit_le x μ).trans (Nat.one_le_pow _ _ S.L_pos)
  have nu (Z : Mat) : ‖Ad (U μ x) Z‖ = ‖Z‖ := GaugeGroup.opNorm_Ad (hU μ x) Z
  have ns (Z : Mat) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg h0.le]
  -- a bound in the unit `a_i` is one in the unit of the lattice
  have one {Z : Mat} {c : ℝ} (h : S.spacing i * ‖Z‖ ≤ c) :
      ‖(S.spacing 0 : ℂ) • Z‖ ≤ S.spacing 0 / S.spacing i * c := by
    rw [ns, div_mul_eq_mul_div, le_div_iff₀ hi]
    linarith [mul_le_mul_of_nonneg_left h h0.le]
  have two {Z : Mat} {c : ℝ} (h : S.spacing i ^ 2 * ‖Z‖ ≤ c) :
      ‖(S.spacing 0 : ℂ) • (S.spacing 0 : ℂ) • Z‖ ≤ (S.spacing 0 / S.spacing i) ^ 2 * c := by
    rw [ns, ns, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (S.spacing 0))]
  have e1 : Ad (V ν x) (lam (x + unit _ ν)) =
      Ad (expU (I • (S.spacing 0 : ℂ) • A' ν x)) (Ad (U ν x) (lam (x + unit _ ν))) := by
    rw [hV _ hb, Ad_mul, mul_smul]
  have e2 : Ad (U μ x) (Ad (V ν (x + unit _ μ)) (lam (x + unit _ μ + unit _ ν))) =
      Ad (expU (I • Ad (U μ x) ((S.spacing 0 : ℂ) • A' ν (x + unit _ μ))))
        (Ad (U μ x) (Ad (U ν (x + unit _ μ)) (lam (x + unit _ μ + unit _ ν)))) := by
    rw [hV _ hb', mul_smul, ← Ad_smul, ← expU_conj]
    simp only [← Ad_mul]
    congr 1
    group
  have dA : Ad (U μ x) ((S.spacing 0 : ℂ) • A' ν (x + unit _ μ)) - (S.spacing 0 : ℂ) • A' ν x =
      (S.spacing 0 : ℂ) • (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U μ (A' ν) x := by
    rw [Ad_smul, ← smul_sub, Ad_sub_eq_smul_Dfw h0.ne']
  have dl (κ : Fin 4) (y : Site S.size) : Ad (U κ y) (lam (y + unit _ κ)) - lam y =
      (S.spacing 0 : ℂ) • D0 (S.spacing 0 : ℂ) U lam κ y := Ad_sub_eq_smul_Dfw h0.ne' U lam κ y
  have dl' : Ad (U μ x) (Ad (U ν (x + unit _ μ)) (lam (x + unit _ μ + unit _ ν))) -
      Ad (U μ x) (lam (x + unit _ μ)) =
      Ad (U μ x) ((S.spacing 0 : ℂ) • D0 (S.spacing 0 : ℂ) U lam ν (x + unit _ μ)) := by
    rw [← Ad_sub, dl]
  have main := norm_psi_twist_sub_le (q := S.spacing 0 / S.spacing i) (m := m)
    (X := lam x) (P := Ad (U ν x) (lam (x + unit _ ν))) (Y := (S.spacing 0 : ℂ) • A' ν x)
    (X' := Ad (U μ x) (lam (x + unit _ μ)))
    (P' := Ad (U μ x) (Ad (U ν (x + unit _ μ)) (lam (x + unit _ μ + unit _ ν))))
    (Y' := Ad (U μ x) ((S.spacing 0 : ℂ) • A' ν (x + unit _ μ))) hq hm
    (hlam.norm_le_self hx₀ hx) (by rw [nu]; exact hlam.norm_le hxμ ⟨x, hx, near⟩)
    (by rw [dl]; exact one (hlam.mul_norm_D0_le_self (b := (μ, x)) (mem_bondsIn.2 ⟨hx₀, hxμ⟩) hx))
    (by rw [dl]; exact one (hlam.mul_norm_D0_le_self (b := (ν, x)) hb hx))
    (by rw [dl', nu]
        exact one (hlam.mul_norm_D0_le (b := (ν, x + unit _ μ)) hb' hx near
          (d1_add_two_le x μ ν i)))
    (by
      rw [dl', dl, Ad_smul, ← smul_sub, Ad_sub_eq_smul_Dfw h0.ne']
      exact two (hlam.mul_norm_grad_le_self hx hp))
    ((one ((hA.A_le (ν, x) hb hx).trans (by linarith : f ≤ 1 / 32))).trans_eq (by rw [mul_one_div]))
    (by
      rw [nu]
      exact (one ((hA.neighbour_le hU hx hp).trans (by linarith : 2 * f ≤ 1 / 32))).trans_eq
        (by rw [mul_one_div]))
    (by rw [dA]; exact (two ((hA.grad_le x hx μ ν hp).trans hf)).trans_eq (by rw [mul_one_div]))
  rw [← e1, ← e2, ← Ad_neg, ← Ad_psi, ← ofReal_smul_twistField h0.ne',
    ← ofReal_smul_twistField h0.ne', Ad_smul, ← smul_sub, Ad_sub_eq_smul_Dfw h0.ne', ns, ns,
    div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at main
  refine le_of_mul_le_mul_left (a := S.spacing 0 ^ 2) ?_ (by positivity)
  linarith

/-- **The size of the field of a twist** (Core `lem:membership-twist`(i)): `a_i ‖𝐀‖ ≤ 4 μ` at the
bonds of `X` which begin in `T`. -/
theorem spacing_mul_norm_twistField_le
    (hV : ∀ b ∈ bondsIn X, V b.1 b.2 = expU ((I * S.spacing 0) • A' b.1 b.2) * U b.1 b.2)
    (hA : IsFieldOfSizeOn S U X T i f A') (hf : f ≤ 1 / 32) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X)
    (hbT : b.2 ∈ T) : S.spacing i * ‖twistField (S.spacing 0) V lam b.1 b.2‖ ≤ 4 * m := by
  have h := (spacing_zero_mul_norm_twistField_le (hV b hb) hm
    (hlam.norm_le_self (mem_bondsIn.1 hb).1 hbT) (hlam.mul_norm_D0_le_self hb hbT)
    ((hA.A_le b hb hbT).trans hf)).1
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hi] at h
  refine le_of_mul_le_mul_left (a := S.spacing 0) ?_ h0
  linarith

/-- **The field of a twist is of the size `17 μ` on `T`** (Core `lem:membership-twist`(i), where the
constant is `2¹⁴`). -/
theorem isFieldOfSizeOn_twistField (hU : LatticeKappa.IsGField G U)
    (hV : ∀ b ∈ bondsIn X, V b.1 b.2 = expU ((I * S.spacing 0) • A' b.1 b.2) * U b.1 b.2)
    (hA : IsFieldOfSizeOn S U X T i f A') (hf : f ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) :
    IsFieldOfSizeOn S U X T i (17 * m) (twistField (S.spacing 0) V lam) :=
  ⟨fun _ hb hbT ↦ (spacing_mul_norm_twistField_le hV hA (by linarith) hm hlam hb hbT).trans
    (by linarith), fun _ hx _ _ hp ↦ sq_mul_norm_Dfw_twistField_le hU hV hA hf hm hlam hx hp⟩

/-- **The differences of the form of a product** (`eq:product-lipschitz` at two neighbouring bonds):
`‖∇_U A'' - ∇_U A' - ∇_U 𝐀‖ ≤ 256 a (‖A'(b')‖ ‖∇_U 𝐀‖ + ‖𝐀(b)‖ ‖∇_U A'‖)` for the form `A''` of
`e^{ia𝐀} e^{iaA'}`, `b'` being the translate of `b`. -/
theorem norm_Dfw_movedForm_sub_sub_le [NeZero N] {n : ℕ} {a : ℝ} (ha : 0 < a)
    {U : Config N n} {μ ν : Fin 4} {x : Site n} (hU : U μ x ∈ G.carrier) {A A' : Form1 N n} (hA : a
    * ‖A ν x‖ ≤ 1 / 32) (hA₂ : a * ‖A ν (x + unit n μ)‖ ≤ 1 / 32) (hA' : a * ‖A' ν x‖ ≤ 1 / 32)
    (hA'₂ : a * ‖A' ν (x + unit n μ)‖ ≤ 1 / 32) :
    ‖Dfw (a : ℂ) U μ (movedForm a A A' ν) x - Dfw (a : ℂ) U μ (A' ν) x -
        Dfw (a : ℂ) U μ (A ν) x‖ ≤
      256 * a * (‖A' ν (x + unit n μ)‖ * ‖Dfw (a : ℂ) U μ (A ν) x‖ +
        ‖A ν x‖ * ‖Dfw (a : ℂ) U μ (A' ν) x‖) := by
  have h := RetainedSmallField.psi_difference (a₀ := a) (u := U μ x) (A₁ := A ν x)
    (A₂ := A ν (x + unit n μ)) (z₁ := A' ν x) (z₂ := A' ν (x + unit n μ)) ha hU hA hA₂ hA' hA'₂
  have hW (f : Form1 N n) : ‖Ad (U μ x) (f ν (x + unit n μ)) - f ν x‖ =
      a * ‖Dfw (a : ℂ) U μ (f ν) x‖ := by
    rw [Ad_sub_eq_smul_Dfw ha.ne', norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  rw [hW A, hW A'] at h
  exact h.trans_eq (by ring)

/-- **(E3) of the twisted configuration** (Core `lem:membership-twist`(ii)): the form
`A'' = a₀⁻¹ Ψ(a₀𝐀, a₀A')` of `𝐔^s = e^{ia₀A''}U` has the numbers `ρ + 169 μ`, if `A'` has the
numbers `ρ ≤ 1/64`. -/
theorem isFieldOfSizeOn_movedForm_twistField [NeZero N] (hU : LatticeKappa.IsGField G U)
    (hV : ∀ b ∈ bondsIn X, V b.1 b.2 = expU ((I * S.spacing 0) • A' b.1 b.2) * U b.1 b.2)
    (hA : IsFieldOfSizeOn S U X T i f A') (hf : f ≤ 1 / 64) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) :
    IsFieldOfSizeOn S U X T i (f + 169 * m)
      (movedForm (S.spacing 0) (twistField (S.spacing 0) V lam) A') := by
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  have h0i := S.spacing_monotone (Nat.zero_le i)
  have small {Z : Mat} (h : S.spacing i * ‖Z‖ ≤ 1 / 32) : S.spacing 0 * ‖Z‖ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right h0i (norm_nonneg Z)).trans h
  refine ⟨fun b hb hbT ↦ ?_, fun x hx μ ν hp ↦ ?_⟩
  · have h1 := hA.A_le b hb hbT
    have h2 := spacing_mul_norm_twistField_le hV hA (by linarith) hm hlam hb hbT
    have h3 := norm_movedForm_sub_sub_le_of_le_one_div_32 h0 (twistField (S.spacing 0) V lam) A'
      (small (h2.trans (by linarith))) (small (h1.trans (by linarith)))
    set Z := twistField (S.spacing 0) V lam b.1 b.2
    set M := movedForm (S.spacing 0) (twistField (S.spacing 0) V lam) A' b.1 b.2
    have h4 : ‖M‖ ≤ ‖A' b.1 b.2‖ + ‖Z‖ + 256 * S.spacing 0 * ‖A' b.1 b.2‖ * ‖Z‖ := by
      have := norm_le_insert' (M - A' b.1 b.2) Z
      have := norm_le_insert' M (A' b.1 b.2)
      linarith
    have h5 : S.spacing i * (S.spacing 0 * ‖A' b.1 b.2‖ * ‖Z‖) ≤ 1 / 64 * (4 * m) :=
      calc _ = (S.spacing 0 * ‖A' b.1 b.2‖) * (S.spacing i * ‖Z‖) := by ring
        _ ≤ (S.spacing i * ‖A' b.1 b.2‖) * (S.spacing i * ‖Z‖) := by gcongr
        _ ≤ _ := mul_le_mul (h1.trans hf) h2 (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h4 hi.le]
  · obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
    have hb : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
    have hb' : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
    have near : d1 x (x + unit _ μ) ≤ S.L ^ i :=
      (WalkLocal.d1_add_unit_le x μ).trans (Nat.one_le_pow _ _ S.L_pos)
    have h1 : S.spacing i * ‖A' ν x‖ ≤ f := hA.A_le (ν, x) hb hx
    have h1' := hA.neighbour_le hU hx hp
    have h2 : S.spacing i * ‖twistField (S.spacing 0) V lam ν x‖ ≤ 4 * m :=
      spacing_mul_norm_twistField_le (b := (ν, x)) hV hA (by linarith) hm hlam hb hx
    have hq : S.spacing 0 / S.spacing i * m ≤ m :=
      mul_le_of_le_one_left hm0 ((div_le_one hi).2 h0i)
    have h2' : S.spacing 0 * ‖twistField (S.spacing 0) V lam ν (x + unit _ μ)‖ ≤
        4 * (S.spacing 0 / S.spacing i * m) :=
      (spacing_zero_mul_norm_twistField_le (b := (ν, x + unit _ μ)) (hV _ hb') hm
        (hlam.norm_le hxμ ⟨x, hx, near⟩) (hlam.mul_norm_D0_le (b := (ν, x + unit _ μ)) hb' hx near
          (d1_add_two_le x μ ν i))
        (h1'.trans (by linarith))).1
    have h3 := norm_Dfw_movedForm_sub_sub_le h0 (hU μ x) (A := twistField (S.spacing 0) V lam)
      (A' := A') (small (h2.trans (by linarith))) (h2'.trans (by linarith))
      (small (h1.trans (by linarith))) (small (h1'.trans (by linarith)))
    have h4 := hA.grad_le x hx μ ν hp
    have h5 := sq_mul_norm_Dfw_twistField_le hU hV hA hf hm hlam hx hp
    set DZ := Dfw (S.spacing 0 : ℂ) U μ (twistField (S.spacing 0) V lam ν) x
    set DA := Dfw (S.spacing 0 : ℂ) U μ (A' ν) x
    set DM := Dfw (S.spacing 0 : ℂ) U μ
      (movedForm (S.spacing 0) (twistField (S.spacing 0) V lam) A' ν) x
    have h6 : ‖DM‖ ≤ ‖DA‖ + ‖DZ‖ + 256 * (S.spacing 0 * ‖A' ν (x + unit _ μ)‖ * ‖DZ‖ +
        S.spacing 0 * ‖twistField (S.spacing 0) V lam ν x‖ * ‖DA‖) := by
      have := norm_le_insert' (DM - DA) DZ
      have := norm_le_insert' DM DA
      linarith
    have h7 : S.spacing i ^ 2 * (S.spacing 0 * ‖A' ν (x + unit _ μ)‖ * ‖DZ‖) ≤
        1 / 32 * (17 * m) :=
      calc _ = (S.spacing 0 * ‖A' ν (x + unit _ μ)‖) * (S.spacing i ^ 2 * ‖DZ‖) := by ring
        _ ≤ _ := mul_le_mul (small (h1'.trans (by linarith))) h5 (by positivity) (by norm_num)
    have h8 : S.spacing i ^ 2 * (S.spacing 0 * ‖twistField (S.spacing 0) V lam ν x‖ * ‖DA‖) ≤
        4 * m * (1 / 64) :=
      calc _ = (S.spacing 0 * ‖twistField (S.spacing 0) V lam ν x‖) *
            (S.spacing i ^ 2 * ‖DA‖) := by ring
        _ ≤ (S.spacing i * ‖twistField (S.spacing 0) V lam ν x‖) *
            (S.spacing i ^ 2 * ‖DA‖) := by gcongr
        _ ≤ _ := mul_le_mul h2 (h4.trans hf) (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (S.spacing i))]

end Bounds

end CoreLean.WilsonLoop
