module

public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.SmoothMoveExcess

/-!
# The third configuration against its argument

Core, `prop:chain-excess`: outside the inner region the third configuration `c₁` is, up to a gauge transformation, a move `e^{ia₀𝔡}𝐔` of the argument `𝐔 = e^{ia₀𝔄}W₀`, the field `𝔡` is small at each site in the
unit of its layer, and the current of `e^{ia₀𝔡}𝐔` is that of the base `W₀` with an excess in divergence form (`eq:chain-excess`, `eq:chain-entry`).  In Lean `c₁` is compared with the second configuration
`c₂ = (e^{ia₀𝔶}W₀)^{k₂}` (`Label.AreSmallOld.IsSecondConfig`), and `c₁` with `c₂` by `DomainSeq.IsCurrentMove`.

## Main definitions

* `DomainSeq.IsExcessOn`: `𝔡` and the forms of the excess of the current, with bounds which depend on the site.

## Main statements

* `DomainSeq.IsCurrentMove.isExcessOn`, `DomainSeq.IsCurrentMove.isExcessOn_of_isCollarFlow`.

## References

* Core `prop:chain-excess`, `eq:chain-excess`, `eq:chain-entry`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The current at an inner bond of a set has its values in `𝔤^c` if the configuration has its values in `G^c` on the bonds of the set. -/
theorem current_mem_lieC_of_mem_bondsIn {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) {X : Finset (Site n)} {U : Config N n} (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.complexified) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    current a hG U b.1 b.2 ∈ G.lieC := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Config N n, ∀ μ x, V μ x = if (μ, x) ∈ bondsIn X then U μ x else 1 := ⟨_, fun _ _ ↦ rfl⟩
  rw [current_congr_of_eqOnBondsIn a hG (U' := V) (fun c hc ↦ ((hV _ _).trans (ite_eq_left hc)).symm) hb]
  refine current_mem a hG (fun μ x ↦ ?_) _ _
  rw [hV]
  split_ifs with hc
  exacts [hU _ hc, one_mem _]

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {T X : Finset (Site S.size)}

/-- **The excess of a move of the argument on a set** (Core `eq:chain-excess`, `eq:chain-entry`): `𝔡` has its values in `𝔤^c`, `N(𝔡; x) ≤ ρ(x)` over the gauge field `U`, and the current of `e^{ia₀𝔡}𝐔` is
that of the base `W₀` with a sum in divergence form whose five numbers at `x` are at most `ρ(x)`, without a part `D_Uψ`, all in the unit of the layer of `x`. -/
structure DomainSeq.IsExcessOn (D : DomainSeq S e he R) (hG : G.LieInput) (X : Finset (Site S.size)) (β : ℝ) (U Ub W₀ : Config N S.size) (ρ : Site S.size → ℝ) (𝔡 : Form1 N S.size) (F : SecondEntryForms N S.size) : Prop where
  form_mem : ∀ b ∈ bondsIn X, 𝔡 b.1 b.2 ∈ G.lieC
  unitNorm_le : ∀ x ∈ X, unitNorm U 𝔡 (D.spacingAt x) x ≤ ρ x
  isFormOf : F.IsFormOf G (S.spacing 0 : ℂ) U X fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) 𝔡 Ub) b.1.1 b.1.2 - current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2
  size_le : ∀ x ∈ X, F.IsOfSizeOn U X {x} (D.toDomSeq.sc x) β (ρ x)
  ψ_eq : F.ψ = 0

/-- The excess with larger bounds. -/
theorem DomainSeq.IsExcessOn.mono {hG : G.LieInput} {β : ℝ} {U Ub W₀ : Config N S.size} {ρ ρ' : Site S.size → ℝ} {𝔡 : Form1 N S.size} {F : SecondEntryForms N S.size} (h : D.IsExcessOn hG X β U Ub W₀ ρ 𝔡 F) (hρ : ∀ x ∈ X, ρ x ≤ ρ' x) :
    D.IsExcessOn hG X β U Ub W₀ ρ' 𝔡 F :=
  ⟨h.form_mem, fun x hx ↦ (h.unitNorm_le x hx).trans (hρ x hx), h.isFormOf, fun x hx ↦ (h.size_le x hx).mono_const (hρ x hx), h.ψ_eq⟩

variable {V₂ W₀ c₁ : Config N S.size} {U : Config N S.size} {t s ν : Site S.size → ℝ} {H y 𝔄 S₀ : Form1 N S.size} {k u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {M m β : ℝ} {hG : G.LieInput}

/-- **The part of the second entry which comes from the last move** (Core, the proof of `prop:chain-excess`, "The second entry"): the difference `J(e^{ia₀𝔡}𝐔) - J(e^{ia₀𝔶}W₀)` as a form `p`. -/
def moveEntryForms (S : Scales) (hG : G.LieInput) (𝔡 : Form1 N S.size) (Ub : Config N S.size) (y : Form1 N S.size) (W₀ : Config N S.size) : SecondEntryForms N S.size :=
  .ofP fun μ x ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) 𝔡 Ub) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) μ x

/-- **The third configuration against its argument** (Core `prop:chain-excess`), from a move of a transform of `e^{ia₀𝔶}W₀` with the bound `t` of the form and of the current, and from the forms `F₀` of the
excess of `J(e^{ia₀𝔶}W₀)`: on a set `X` whose bonds which start in `X` lie in `T`, `c₁ = (e^{ia₀𝔡}𝐔)^{ku}` for `𝐔 = e^{ia₀𝔄}W₀`, and `𝔡` has the excess `8(Mt(x) + N(𝔶; x) + N(𝔄; x)) + ν(x) + 2Ms(x)`. -/
theorem DomainSeq.IsCurrentMove.isExcessOn (h : D.IsCurrentMove hG T V₂ t H k c₁) (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T) (hU : IsGField G U) (hV₂ : EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) y W₀).gauge u))
    (hu : ∀ x ∈ T, u x ∈ G.lieCStabilizer) (hM : 0 ≤ M) (hAd : ∀ x ∈ X, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ M * ‖Z‖) (hW₀ : ∀ x ∈ X, ∀ μ, W₀ μ x = expMul (S.spacing 0 : ℂ) S₀ U μ x) (hW₀c : ∀ b ∈ bondsIn X, W₀ b.1 b.2 ∈ G.complexified)
    (hyc : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC) (h𝔄c : ∀ b ∈ bondsIn X, 𝔄 b.1 b.2 ∈ G.lieC) (hy : ∀ x ∈ X, unitNorm U y (D.spacingAt x) x ≤ m) (hS₀ : ∀ x ∈ X, unitNorm U S₀ (D.spacingAt x) x ≤ m)
    (h𝔄 : ∀ x ∈ X, unitNorm U 𝔄 (D.spacingAt x) x ≤ m) (hm : m ≤ 1 / 4096) (hMt : ∀ x ∈ X, M * t x ≤ 1 / 4096) (ht₄ : ∀ x ∈ X, t x ≤ 1 / 4) {F₀ : SecondEntryForms N S.size}
    (hF₀ : F₀.IsFormOf G (S.spacing 0 : ℂ) U X fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) b.1.1 b.1.2 - current (S.spacing 0 : ℂ) hG W₀ b.1.1 b.1.2)
    (hψ : F₀.ψ = 0) (hν : ∀ x ∈ X, F₀.IsOfSizeOn U X {x} (D.toDomSeq.sc x) β (ν x)) (hts : ∀ x ∈ X, t x ≤ s x) (hts' : ∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, t (b.2 - unit _ μ) ≤ s b.2) :
    D.IsExcessOn hG X β U (expMul (S.spacing 0 : ℂ) 𝔄 W₀) W₀ (fun x ↦ 8 * (M * t x + unitNorm U y (D.spacingAt x) x + unitNorm U 𝔄 (D.spacingAt x) x) + ν x + 2 * M * s x) (excessForm S u H y 𝔄)
        (F₀ + moveEntryForms S hG (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀) y W₀) ∧
      EqOnBondsIn X c₁ ((expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀)).gauge fun x ↦ k x * u x) := by
  have h₀ := S.spacing_pos 0
  have hXT' : X ⊆ T := fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1
  have hbT {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) : b ∈ bondsIn T := hXT b.2 (mem_bondsIn.1 hb).1 b.1
  have ha (x : Site S.size) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hmem {Z : Matrix (Fin N) (Fin N) ℂ} (c : ℂ) (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem c hZ
  -- the sizes of the forms at a bond of `X`
  have small {c : Form1 N S.size} {x : Site S.size} (hc : unitNorm U c (D.spacingAt x) x ≤ m) (μ : Fin 4) : S.spacing 0 * ‖c μ x‖ ≤ 1 / 4096 :=
    ((mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans ((mul_norm_le_unitNorm (U := U) (D.spacingAt_pos x).le μ).trans hc)).trans hm
  have hH {x : Site S.size} (hx : x ∈ X) (μ : Fin 4) : S.spacing 0 * ‖Ad (u x)⁻¹ (H μ x)‖ ≤ 1 / 4096 := by
    have h₁ := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ x) μ) (D.spacingAt_pos x).le).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.size_le x (hXT' hx)))
    calc _ ≤ D.spacingAt x * (M * ‖H μ x‖) := mul_le_mul (ha x) (hAd x hx _) (norm_nonneg _) (D.spacingAt_pos x).le
      _ = M * (D.spacingAt x * ‖H μ x‖) := by ring
      _ ≤ M * t x := mul_le_mul_of_nonneg_left h₁ hM
      _ ≤ _ := hMt x hx
  have hm₂ {x : Site S.size} (hx : x ∈ X) (μ : Fin 4) : S.spacing 0 * ‖movedForm (S.spacing 0) y (-𝔄) μ x‖ ≤ 1 / 1024 := by
    have h₁ := mul_norm_movedForm_le (A := y) (A' := -𝔄) (η := 1 / 4096) (η' := 1 / 4096) le_rfl (small (hy x hx) μ) (by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact small (h𝔄 x hx) μ) (by norm_num) (by norm_num)
    exact h₁.trans (by norm_num)
  have nsm (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have h𝔡c : ∀ b ∈ bondsIn X, excessForm S u H y 𝔄 b.1 b.2 ∈ G.lieC := fun b hb ↦ by
    have hx := (mem_bondsIn.1 hb).1
    have h₁ : movedForm (S.spacing 0) y (-𝔄) b.1 b.2 ∈ G.lieC := by
      rw [movedForm_apply]
      refine hmem _ (psi_mem_lieC hG (hmem _ (hyc b hb)) (hmem _ ((G.lieCSubmodule hG).neg_mem (h𝔄c b hb))) ?_ ?_)
      · exact (nsm _).trans_lt ((small (hy _ hx) b.1).trans_lt (by norm_num))
      · rw [nsm, Pi.neg_apply, Pi.neg_apply, norm_neg]
        exact (small (h𝔄 _ hx) b.1).trans_lt (by norm_num)
    rw [excessForm, movedForm_apply]
    exact hmem _ (psi_mem_lieC hG (hmem _ ((G.lieCStabilizer.inv_mem (hu b.2 (hXT' hx))) _ |>.2 (h.mem_lieC _ _))) (hmem _ h₁) ((nsm _).trans_lt ((hH hx b.1).trans_lt (by norm_num))) ((nsm _).trans_lt ((hm₂ hx b.1).trans_lt (by norm_num))))
  -- the configuration
  have heq : EqOnBondsIn X c₁ ((expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀)).gauge fun x ↦ k x * u x) := fun b hb ↦ by
    have hx := (mem_bondsIn.1 hb).1
    exact h.eq_gauge_excessForm (hbT hb) (hV₂ b (hbT hb)) ((hH hx b.1).trans_lt (by norm_num)) ((small (hy _ hx) b.1).trans_lt (by norm_num)) ((small (h𝔄 _ hx) b.1).trans_lt (by norm_num))
      ((hm₂ hx b.1).trans_lt (by norm_num))
  -- the current of `e^{ia₀𝔡}𝐔` is that of `c₁`, transformed back
  have hcur {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀)) b.1 b.2 =
      Ad (k b.2 * u b.2)⁻¹ (current (S.spacing 0 : ℂ) hG c₁ b.1 b.2) := by
    obtain ⟨v, hv, hvu⟩ := exists_forall_mem_lieCStabilizer_eqOn (u := fun x ↦ k x * u x) fun x hx ↦ G.lieCStabilizer.mul_mem (G.complexified_le_lieCStabilizer hG (h.gauge_mem_complexified x)) (hu x hx)
    rw [current_congr_of_eqOnBondsIn _ hG (heq.trans (EqOnBondsIn.gauge (fun _ _ ↦ rfl) fun z hz ↦ (hvu z (hXT' hz)).symm)) hb, current_gauge_of_mem_lieCStabilizer _ hG _ hv, AdF1,
      hvu _ (hXT' (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1), ← Ad_mul, inv_mul_cancel, Ad_one]
  have hexp {c : Form1 N S.size} {V : Config N S.size} (hc : ∀ b ∈ bondsIn X, c b.1 b.2 ∈ G.lieC) (hV : ∀ b ∈ bondsIn X, V b.1 b.2 ∈ G.complexified) : ∀ b ∈ bondsIn X, expMul (S.spacing 0 : ℂ) c V b.1 b.2 ∈ G.complexified := fun b hb ↦
    G.complexified.mul_mem (by rw [mul_smul]; exact expU_mem_complexified hG (hmem _ (hc b hb))) (hV b hb)
  obtain ⟨p, hp', hp⟩ : ∃ p : Form1 N S.size, moveEntryForms S hG (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀) y W₀ = .ofP p ∧ ∀ μ x, p μ x = current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀)) μ x -
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) μ x := ⟨_, rfl, fun _ _ ↦ rfl⟩
  have hpm : ∀ b ∈ innerBondsIn X, p b.1 b.2 ∈ G.lieC := fun b hb ↦ by
    rw [hp]
    exact (G.lieCSubmodule hG).sub_mem (current_mem_lieC_of_mem_bondsIn _ hG (hexp h𝔡c (hexp h𝔄c hW₀c)) hb) (current_mem_lieC_of_mem_bondsIn _ hG (hexp hyc hW₀c) hb)
  have hpn {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) : D.spacingAt b.2 ^ 3 * ‖p b.1 b.2‖ ≤ 2 * M * s b.2 := by
    have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    rw [hp, hcur hb]
    exact h.norm_current_sub_le hV₂ hu hM (hAd _ hx) (innerBondsIn_mono hXT' hb) (hts _ hx) (fun μ hμ ↦ hts' b hb μ hμ) (ht₄ _ hx)
  rw [hp']
  refine ⟨⟨h𝔡c, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, by rw [SecondEntryForms.add_ψ, hψ, SecondEntryForms.ofP_ψ, add_zero]⟩, heq⟩
  · have h₁ := h.toIsSmoothLayerMove.unitNorm_excessForm_le (y := y) (𝔄 := 𝔄) hU (hXT x hx) (fun μ ↦ hV₂ _ (hXT x hx μ)) (hW₀ x hx) hM (hAd x hx) (hy x hx) (hS₀ x hx) (h𝔄 x hx) hm (hMt x hx)
    have h₂ : 0 ≤ ν x := (by positivity : (0 : ℝ) ≤ _).trans ((hν x hx).ψ_le x (mem_singleton_self x) hx)
    have h₃ : 0 ≤ 2 * M * s x := mul_nonneg (by positivity) ((h.bound_nonneg (hXT' hx)).trans (hts x hx))
    linarith only [h₁, h₂, h₃]
  · have h₁ := hF₀.add hG (SecondEntryForms.isFormOf_ofP (a := (S.spacing 0 : ℂ)) (U := U) (J := fun b ↦ p b.1.1 b.1.2) hpm fun b hb ↦ rfl)
    refine ⟨h₁.K_mem, h₁.K_antisymm, h₁.ψ_mem, h₁.p_mem, fun b hb ↦ Eq.trans ?_ (h₁.eq b hb)⟩
    simp only [Pi.add_apply, hp]
    abel
  · have h₁ : (SecondEntryForms.ofP p).IsOfSizeOn U X {x} (D.toDomSeq.sc x) β (2 * M * s x) := by
      have h₃ : 0 ≤ 2 * M * s x := mul_nonneg (by positivity) ((h.bound_nonneg (hXT' hx)).trans (hts x hx))
      refine ⟨fun z _ μ κ _ ↦ ?_, .zero (by positivity), fun z _ _ ↦ ?_, .zero (by positivity), fun b hb hbx ↦ ?_⟩
      · simpa using h₃
      · simpa using h₃
      · obtain rfl := mem_singleton.1 hbx
        exact hpn hb
    refine ((hν x hx).add h₁).mono_const ?_
    have h₂ : 0 ≤ M * t x := mul_nonneg hM (h.bound_nonneg (hXT' hx))
    have h₆ := unitNorm_nonneg (U := U) (c := y) (x := x) (D.spacingAt_pos x).le
    have h₇ := unitNorm_nonneg (U := U) (c := 𝔄) (x := x) (D.spacingAt_pos x).le
    linarith only [h₂, h₆, h₇]

/-- **The third configuration against its argument, from the collar flow of the second link** (Core `prop:chain-excess`): `𝔶` is the field of the flow of a link with the base `W₀` over the reference field `V`,
the sites of `X` have their unit balls in the domain of the link, their units in `D` are at most those of the link, and `σ(x)` bounds the sources of the link near `x`.  All excesses are in the units of `D`. -/
theorem DomainSeq.IsCurrentMove.isExcessOn_of_isCollarFlow {e' R' : ℕ} [NeZero R'] {he' : e' ≤ S.mT} {e'' R'' : ℕ} {he'' : e'' ≤ S.mT} {𝔖 : LocalisedSetting he'' R'' he' R'} {ν : FlowNumbers} {Cfl cg t₀ τ₀ : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {I : FlowArgument N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {σ : Site S.size → ℝ} (h : D.IsCurrentMove hG T V₂ t H k c₁) (hfl : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t₀ τ₀ I y g)
    (hbase : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config) (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R'' * S.L ^ e'') (ht₀ : 0 ≤ t₀) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t₀) (hrate : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl)
    (hCβ : 0 ≤ Cβ β) (hβ : 0 < β) (hβd : β ≤ ν.βd) (hβ₁ : β ≤ 1) (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T) (hX : ∀ x ∈ X, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) (hD : ∀ x ∈ X, D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x)
    (hV₂ : EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) y I.config).gauge u)) (hu : ∀ x ∈ T, u x ∈ G.lieCStabilizer) (hM : 0 ≤ M) (hAd : ∀ x ∈ X, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ M * ‖Z‖) (h𝔄c : ∀ b ∈ bondsIn X, 𝔄 b.1 b.2 ∈ G.lieC)
    (h𝔄 : ∀ x ∈ X, unitNorm (V.extend 1).toConfig 𝔄 (D.spacingAt x) x ≤ 1 / 4096)
    (hσ : ∀ x ∈ X, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig I.move I.exponent x' ≤ σ x) (hσs : ∀ x ∈ X, 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) ≤ 1)
    (hσm : ∀ x ∈ X, (Cfl + Cβ β) * σ x ≤ 1 / 4096) (hτ₀ : τ₀ ≤ 1 / 4096) (hMt : ∀ x ∈ X, M * t x ≤ 1 / 4096) (ht₄ : ∀ x ∈ X, t x ≤ 1 / 4) (hts : ∀ x ∈ X, t x ≤ s x) (hts' : ∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, t (b.2 - unit _ μ) ≤ s b.2) :
    D.IsExcessOn hG X β (V.extend 1).toConfig (expMul (S.spacing 0 : ℂ) 𝔄 I.config) I.config
        (fun x ↦ 8 * (M * t x + (Cfl + Cβ β) * σ x + unitNorm (V.extend 1).toConfig 𝔄 (D.spacingAt x) x) + 5125 * N * ((Cfl + Cβ β) * σ x) + 2 * M * s x) (excessForm S u H y 𝔄)
        (.ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig I.config y + moveEntryForms S hG (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 I.config) y I.config) ∧
      EqOnBondsIn X c₁ ((expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 I.config)).gauge fun x ↦ k x * u x) := by
  have hself (x : Site S.size) : d1 x x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by simp [d1, cd_zero]
  have hXY : X ⊆ 𝔖.Y := fun x hx ↦ hX x hx x (hself x)
  have hXX : X ⊆ 𝔖.X := hXY.trans 𝔖.Y_subset_X
  have hbX {x : Site S.size} (hx : x ∈ X) (μ : Fin 4) : (μ, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨hXX hx, 𝔖.add_unit_mem_X (hXY hx) μ⟩
  have hle {x : Site S.size} (hx : x ∈ X) : D.spacingAt x ≤ 𝔖.D.spacingAt x := S.spacing_monotone (hD x hx)
  have hN (c : Form1 N S.size) {x : Site S.size} (hx : x ∈ X) : unitNorm (V.extend 1).toConfig c (D.spacingAt x) x ≤ unitNorm (V.extend 1).toConfig c (𝔖.D.spacingAt x) x := unitNorm_mono_unit (D.spacingAt_pos x).le (hle hx)
  have hflow {x : Site S.size} (hx : x ∈ X) := hfl.unitNorm_add_unitHolder_le hrate hCfl hβ hβd (hXY hx) (hσ x hx)
  have hy {x : Site S.size} (hx : x ∈ X) : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ (Cfl + Cβ β) * σ x := (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hflow hx)
  have hh {x : Site S.size} (hx : x ∈ X) : 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ (Cfl + Cβ β) * σ x := (le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans (hflow hx)
  have hyc : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lieC := fun b hb ↦ hfl.form_mem b (bondsIn_mono hXX hb)
  have hVc : ∀ b ∈ bondsIn X, (V.extend 1).toConfig b.1 b.2 ∈ G.complexified := fun b _ ↦ hGc ((V.extend 1).isGField_toConfig b.1 b.2)
  have hW₀c : ∀ b ∈ bondsIn X, I.config b.1 b.2 ∈ G.complexified := fun b hb ↦ by
    rw [hbase.eq b (bondsIn_mono hXX hb)]
    exact G.complexified.mul_mem (by rw [mul_smul]; exact expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ (hbase.form_mem b (bondsIn_mono hXX hb)))) (hVc b hb)
  -- the forms of the excess of the second link, in the units of `D`
  have hF₀ : ∀ x ∈ X, (SecondEntryForms.ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig I.config y).IsOfSizeOn (V.extend 1).toConfig X {x} (D.toDomSeq.sc x) β (5125 * N * ((Cfl + Cβ β) * σ x)) := fun x hx ↦ by
    have h₁ := 𝔖.isOfSizeOn_ofMove hGc hRM ht₀ hV hbase.eq hbase.form_mem hβ.le hβ₁ (hσs x hx) hXY hx (fun x' _ hd ↦ hbase.unitNorm_le x' (hX x hx x' hd)) (hy hx) (hh hx) hyc
    have hγ : 0 ≤ 5125 * N * ((Cfl + Cβ β) * σ x) := by
      have := LocalisedSetting.unitHolder_nonneg.trans (hh hx)
      positivity
    have h₀ := S.spacing_pos (𝔖.D.toDomSeq.sc x)
    exact (h₁.of_scale_le (hD x hx) hγ hβ.le).mono_const (mul_le_of_le_one_left hγ (pow_le_one₀ (div_nonneg (S.spacing_pos _).le h₀.le) ((div_le_one h₀).2 (S.spacing_monotone (hD x hx)))))
  obtain ⟨hF, heq⟩ := h.isExcessOn (S₀ := I.form) (𝔄 := 𝔄) (m := 1 / 4096) hXT (V.extend 1).isGField_toConfig hV₂ hu hM hAd (fun x hx μ ↦ hbase.eq _ (hbX hx μ)) hW₀c hyc h𝔄c (fun x hx ↦ (hN y hx).trans ((hy hx).trans (hσm x hx)))
    (fun x hx ↦ (hN _ hx).trans ((hbase.unitNorm_le x (hXY hx)).trans hτ₀)) h𝔄 le_rfl hMt ht₄ (SecondEntryForms.isFormOf_ofMove _ hG hVc hW₀c hyc) rfl hF₀ hts hts'
  refine ⟨hF.mono fun x hx ↦ ?_, heq⟩
  have h₁ := (hN y hx).trans (hy hx)
  linarith only [h₁]

end CoreLean.WilsonLoop
