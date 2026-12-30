module

public import CoreLean.BGA4
public import CoreLean.BGA7
public import CoreLean.GridVWFam2
public import CoreLean.LAStepFamilies
public import CoreLean.LAFirstBg

@[expose] public section

/-! # The background quadruple of a step

BALABAN_CORE.tex, proof of `prop:localised-action`: the quadruple `(U_{n+1}, 0, 0, J(U_{n+1}))` of the background is
admissible for the walk sequence of the old sequence, the expansions of `prop:parameter-field`(i) hold there, and its
first linear field `G̃(J)J` vanishes since the background is critical for the old sequence too.
* `bgV` : the vector `(0, 0, 0, J(U))` with `Quad.move U (bgV U) = (U, 0, 0, J(U))` (`move_bgV`).
* `StepBg` : the hypotheses on the background quadruple in the parts of `prop:localised-action`.
* `step_background` : they hold if the constant of the background is at most `c min{1, γ}`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology CompressedInverse ConcretePairing SFBounds RetainedUnit RetainedSmallField RetainedVariational
  BlockFormDirichlet RetainedGauge

variable {N : ℕ} [NeZero N]

/-- The vector `(0, 0, 0, J(U))` of the background. -/
def bgV {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T) := (0, 0, 0, current (PairConcrete.aC T) hG U)

theorem move_bgV {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    Quad.move U (bgV hG T U) = ⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩ :=
  quad_eq_move (T := T) ⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩

/-- **The hypotheses on the background quadruple** in the parts of `prop:localised-action`, at a sequence `T`. -/
structure StepBg {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] (RW RX : ℕ) (ccube cE γ β : ℝ)
    {IH I0 IT : Type} (KH : IH → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (K0 : I0 → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (KT : IT → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T))
    (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)) (U : Config N (SequenceAverages.N0 T)) : Prop where
  conf : (Quad.move U' v).U = U
  lie : LieCQuad G v
  skew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x
  adm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v)
  expH : IsWalkExpansion KH (Quad.move U' v)
    (LinearMap.toContinuousLinearMap (hpiD hG (T.ef ⁻¹' ΩD) (Quad.move U' v)))
  idH : hpiD hG (T.ef ⁻¹' ΩD) (Quad.move U' v) =
    dirichletHpi hG ΩD (Quad.move U' v).U (Quad.move U' v).J
  exp0 : ∃ Inv : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ),
    IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD T hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        (T.ef ⁻¹' ΩD) (PairConcrete.aC_ne T))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar T (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)) ∧
    ∀ ν, dirichletH0 hG ΩD (Quad.move U' v).U ν = SFBounds.GsD T hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      (T.ef ⁻¹' ΩD) (PairConcrete.aC_ne T) (QseqStar T (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG T ν)))
  expT : IsWalkExpansion KT (Quad.move U' v)
    ((LinearMap.toContinuousLinearMap (gtD hG (T.ef ⁻¹' ΩD) (Quad.move U' v))).comp
      (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U)))
  idT : gtD hG (T.ef ⁻¹' ΩD) (Quad.move U' v) =
    retainedSecondProjectedGreen hG ΩD (Quad.move U' v).U (Quad.move U' v).J
  curr : (Quad.move U' v).J = current (PairConcrete.aC T) hG (Quad.move U' v).U
  src : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC T) hG (Quad.move U' v).U
  crit : retainedSecondProjectedGreen hG ΩD (Quad.move U' v).U
    (current (PairConcrete.aC T) hG (Quad.move U' v).U) (current (PairConcrete.aC T) hG (Quad.move U' v).U) = 0

/-- **`StepBg` from the families of `prop:parameter-field`** at an admissible background with `G̃(J)J = 0`. -/
theorem stepBg_of_families {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW)
    {β γ γb aw ccube cE B δ : ℝ} (hF : ParamFamilies hG T hme heM hD hRW hRXW β γ γb aw ccube cE B δ)
    (U : Config N (SequenceAverages.N0 T)) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hW : WalkConfig G T ΩD aw U)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      ⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩)
    (hcrit : retainedSecondProjectedGreen hG ΩD U (current (PairConcrete.aC T) hG U)
      (current (PairConcrete.aC T) hG U) = 0) :
    StepBg hG T hD RW RX ccube cE γ β (tKH hme heM hD G hG hRW hRXW γb) (tKH0 hme heM hD G hG hRW hRXW γb)
      (tKGt hme heM hD G hG hRW hRXW γb) U (bgV hG T U) U := by
  unfold ParamFamilies at hF
  obtain ⟨bH, b0, bT, ⟨-, -, -, -, -, hH1, hH2⟩, ⟨-, -, -, -, -, -, h01⟩, ⟨-, -, -, -, -, hT1, hT2⟩⟩ := hF
  have hgood : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
        (⟨U, 0, 0, current (PairConcrete.aC T) hG U⟩ : Quad T N) ∧ WalkConfig G T ΩD aw U ∧
      (∀ μ ν x, (0 : Form2 N (SequenceAverages.N0 T)) ν μ x = -(0 : Form2 N (SequenceAverages.N0 T)) μ ν x) ∧
      ∀ x, (0 : Form0 N (SequenceAverages.N0 T)) x ∈ G.lieC :=
    ⟨hadm, hW, fun _ _ _ => neg_zero.symm, fun _ => G.lie_subset_lieC G.zero_mem_lie⟩
  have hsrc : retainedTripleSource U (0, 0, current (PairConcrete.aC T) hG U) = current (PairConcrete.aC T) hG U := by
    funext i x
    simp [retainedTripleSource, landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
  obtain ⟨Inv, -, hI1, hI2⟩ := h01 _ hgood
  refine ⟨by rw [move_bgV], ⟨fun _ _ => G.lie_subset_lieC G.zero_mem_lie, fun _ _ _ => G.lie_subset_lieC G.zero_mem_lie, fun _ => G.lie_subset_lieC G.zero_mem_lie,
    fun μ x => G.lie_subset_lieC (CoreLean.current_mem_lie hG _ hU μ x)⟩, fun _ _ _ => neg_zero.symm, ?_, ?_, ?_, ⟨Inv, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [move_bgV]
  · exact hadm
  · exact hH1 _ hgood
  · exact hH2 _ hgood
  · exact hI1
  · exact hI2
  · exact hT1 _ hgood
  · exact hT2 _ hgood
  · exact hsrc
  · exact hsrc
  · exact hcrit

omit [NeZero N] in
private lemma mul_lt_of_le_div_succ {X t α : ℝ} (hX : 0 ≤ X) (ht : 0 < t) (h : α ≤ t / (X + 1)) :
    X * α < t := by
  have hX1 : 0 < X + 1 := by linarith only [hX]
  have h1 : X * α ≤ X * (t / (X + 1)) := mul_le_mul_of_nonneg_left h hX
  have h2 : X * (t / (X + 1)) = t - t / (X + 1) := by field_simp; ring
  have h3 : 0 < t / (X + 1) := div_pos ht hX1
  linarith only [h1, h2, h3]

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The background is admissible for the walk sequence**, regular on a support of the step, for the spaces of the walks with and without the conditions of
the step `n + 1`, and a configuration of the walks, if its constant is at most `c min{1, γ}` and the block size is large. -/
theorem step_background_admΓ (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (RW : ℕ) :
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∃ M₁ : ℝ, ∀ aw ccube cE cGam cGam' : ℝ, 0 < aw → 0 < cGam' →
      cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → M₁ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (hM : 12 ≤ (TT).L ^ (TT).mM) (hR : 12 * (TT).L ≤ (TT).R)
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] (β : ℝ) (RX : ℕ)
      (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α → α ≤ c * min 1 γ →
      WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) Set.univ
        (⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩ : Quad (TT) N) ∧
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
        (⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩ : Quad (TT) N) ∧
      WalkConfig G (TT) ΩD aw U := by
  obtain ⟨c5', B2', m₁, hc5', hB2', HA⟩ := background_admissible G hG hGc hconn R₀ h28
  obtain ⟨c₅, B₂, m₂, hc₅, hB₂, HW⟩ := walkConfig_background G hG hGc hconn R₀
  have hLp := R₀.Lpos
  obtain ⟨m₃, hm₃⟩ : ∃ m₃ : ℕ, 6 * R₀.L * (21 * R₀.L) * R₀.L ^ max m₁ m₂ ≤ R₀.L ^ m₃ :=
    ⟨6 * R₀.L * (21 * R₀.L) * R₀.L ^ max m₁ m₂, (Nat.lt_pow_self (by omega)).le⟩
  refine ⟨max m₂ m₃, fun mw hmw => ?_⟩
  refine ⟨(((20 + 2 * RW) * R₀.L * R₀.L ^ mw + 6 * R₀.L * (21 * R₀.L) * R₀.L ^ mw : ℕ) : ℝ),
    fun aw ccube cE cGam cGam' haw hcG' hcGG hcGE hcEc => ?_⟩
  -- the coefficients of `α` in the conditions
  have hL0 : (0 : ℝ) ≤ (R₀.L : ℝ) := Nat.cast_nonneg _
  have hMs : (0 : ℝ) ≤ (2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁ := by positivity
  have hX1 : (0 : ℝ) ≤ ((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) * (R₀.L : ℝ) ^ 3 :=
    mul_nonneg hMs (pow_nonneg hL0 _)
  have hX2 : (0 : ℝ) ≤ 2 * (R₀.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) *
      (R₀.L : ℝ) ^ 3 := by positivity
  have hX3 : (0 : ℝ) ≤ (R₀.L : ℝ) ^ 3 := pow_nonneg hL0 _
  have hX4 : (0 : ℝ) ≤ 20 * (R₀.L : ℝ) * (R₀.L : ℝ) ^ mw * (R₀.L : ℝ) ^ 3 := by positivity
  have hX5 : (0 : ℝ) ≤ (R₀.L : ℝ) ^ mw * (B₂ * (R₀.L : ℝ) ^ 3) := by positivity
  refine ⟨min (c5' / (((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) * (R₀.L : ℝ) ^ 3 + 1))
    (min (cGam' / (2 * (R₀.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) *
      (R₀.L : ℝ) ^ 3 + 1)) (min (1 / ((R₀.L : ℝ) ^ 3 + 1)) (min (c₅ / (20 * (R₀.L : ℝ) * (R₀.L : ℝ) ^ mw *
        (R₀.L : ℝ) ^ 3 + 1)) (aw / ((R₀.L : ℝ) ^ mw * (B₂ * (R₀.L : ℝ) ^ 3) + 1))))),
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))),
    ?_⟩
  intro γ hγ S n hSL hnk h10 hM₁ hmw' hC hM hR ΩD hD hWD β RX W hW U α hα hUG hreg hαc
  have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hmwS : mw ≤ S.mM := hmw'
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  -- the sizes
  have hM₁' : (20 + 2 * RW) * S.L * S.L ^ mw + 6 * S.L * (21 * S.L) * S.L ^ mw ≤ S.L ^ S.mM := by
    rw [hSL] at hM₁ ⊢
    exact_mod_cast hM₁
  have hm₃' : ∀ m ≤ max m₁ m₂, 6 * S.L * (21 * S.L) * S.L ^ m ≤ S.L ^ mw := fun m hm => by
    rw [hSL]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLp hm)).trans
      (hm₃.trans (Nat.pow_le_pow_right hLp ((le_max_right _ _).trans hmw)))
  have hR6 : 6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h1 : 6 * S.L * (21 * S.L) * S.L ^ mw ≤ (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw := by
      rw [mul_assoc S.R, ← hsplit]
      exact ((Nat.le_add_left _ _).trans hM₁').trans (Nat.le_mul_of_pos_left _ S.one_le_R)
    exact_mod_cast h1
  -- the conditions on `α`
  set c := min (c5' / (((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) * (R₀.L : ℝ) ^ 3 + 1))
    (min (cGam' / (2 * (R₀.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * R₀.L * (R₀.L : ℝ) ^ mw + 2 * (R₀.L : ℝ) ^ m₁) *
      (R₀.L : ℝ) ^ 3 + 1)) (min (1 / ((R₀.L : ℝ) ^ 3 + 1)) (min (c₅ / (20 * (R₀.L : ℝ) * (R₀.L : ℝ) ^ mw *
        (R₀.L : ℝ) ^ 3 + 1)) (aw / ((R₀.L : ℝ) ^ mw * (B₂ * (R₀.L : ℝ) ^ 3) + 1))))) with hcdef
  have hc0 : 0 ≤ c := le_min (by positivity) (le_min (by positivity) (le_min (by positivity)
    (le_min (by positivity) (by positivity))))
  have hα1 : α ≤ c := hαc.trans (mul_le_of_le_one_right hc0 (min_le_left _ _))
  obtain ⟨a1, a'⟩ := le_min_iff.1 hα1
  obtain ⟨a2, a'⟩ := le_min_iff.1 a'
  obtain ⟨-, a'⟩ := le_min_iff.1 a'
  obtain ⟨a4, a5⟩ := le_min_iff.1 a'
  have a3 : α ≤ γ / ((R₀.L : ℝ) ^ 3 + 1) := by
    have h1 : c ≤ 1 / ((R₀.L : ℝ) ^ 3 + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc α ≤ c * γ := hαc.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc0)
      _ ≤ 1 / ((R₀.L : ℝ) ^ 3 + 1) * γ := mul_le_mul_of_nonneg_right h1 hγ.le
      _ = γ / ((R₀.L : ℝ) ^ 3 + 1) := by ring
  have b1 := mul_lt_of_le_div_succ hX1 hc5' a1
  have b2 := mul_lt_of_le_div_succ hX2 hcG' a2
  have b3 := mul_lt_of_le_div_succ hX3 hγ a3
  have b4 := mul_lt_of_le_div_succ hX4 hc₅ a4
  have b5 := mul_lt_of_le_div_succ hX5 haw a5
  rw [← and_assoc]
  refine ⟨HA S n hSL hnk.le h10 mw RW hmw' ((Nat.le_add_right _ _).trans hM₁') (hm₃' m₁ (le_max_left _ _)) hC hM hR hD ccube cE cGam cGam' γ β RX
    hcGG hcGE hcEc W hW U α hα hUG hreg ?_ ?_ ?_, HW S n hSL mw RW hmw' hC ((le_max_left _ _).trans hmw) (hm₃' m₂ (le_max_right _ _)) hR6 ΩD W hW U α aw hα
    hUG hreg ?_ ?_⟩
  · rw [hLr]; linarith only [b1]
  · rw [hLr]; linarith only [b2]
  · rw [hLr]; exact b3
  · rw [hLr]; linarith only [b4]
  · rw [hLr]; linarith only [b5]

/-- **The background is admissible for the walk sequence**, regular on a support of the step, and a configuration of the walks, if its constant is at most
`c min{1, γ}` and the block size is large. -/
theorem step_background_adm (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (RW : ℕ) :
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∃ M₁ : ℝ, ∀ aw ccube cE : ℝ, 0 < aw → 0 < cE → cE ≤ ccube →
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → M₁ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (hM : 12 ≤ (TT).L ^ (TT).mM) (hR : 12 * (TT).L ≤ (TT).R)
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] (β : ℝ) (RX : ℕ)
      (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α → α ≤ c * min 1 γ →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
        (⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩ : Quad (TT) N) ∧
      WalkConfig G (TT) ΩD aw U := by
  obtain ⟨mw₁, H⟩ := step_background_admΓ G hG hGc hconn R₀ h28 RW
  refine ⟨mw₁, fun mw hmw => ?_⟩
  obtain ⟨M₁, H1⟩ := H mw hmw
  refine ⟨M₁, fun aw ccube cE haw hcE hcEc => ?_⟩
  obtain ⟨c, hc, H2⟩ := H1 aw ccube cE cE cE haw hcE le_rfl le_rfl hcEc
  exact ⟨c, hc, fun γ hγ S n hSL hn h10 hM₁ hmw' hC hM hR _ hD _ β RX W hW U α hα hUG hreg hαc =>
    (H2 γ hγ S n hSL hn h10 hM₁ hmw' hC hM hR hD β RX W hW U α hα hUG hreg hαc).2⟩

/-- **`G̃(J)J = 0` at the background** for the walk sequence, from a chart of the old sequence with any block size. -/
theorem crit_of_chart {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw : ℕ} (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {md : ℕ} (hmd : md ≤ S.mM) {U : Config N (SequenceAverages.N0 S)}
    {ΩD : Set (Tor (ellT (oldSeq (reblockOf S md hmd) n).L (oldSeq (reblockOf S md hmd) n).mT))}
    {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD}
    (hd : ChartFacts d a₅ B₅) :
    retainedSecondProjectedGreen (S := TT) hG ΩD U (current (PairConcrete.aC (TT)) hG U)
      (current (PairConcrete.aC (TT)) hG U) = 0 := by
  have h1 := (hd.conf.2.2 hd.crit_on).2.1
  have e1 := secondGreen_reblock (ΩD := ΩD) hG S n md hmd U (current (PairConcrete.aC (oldSeq S n)) hG U)
  have e2 := secondGreen_reblock (ΩD := ΩD) hG S n mw hmw' U (current (PairConcrete.aC (oldSeq S n)) hG U)
  exact (congrArg (fun T => T (current (PairConcrete.aC (oldSeq S n)) hG U)) (e2.trans e1.symm)).trans h1

end WalkFamilies
end CoreLean
