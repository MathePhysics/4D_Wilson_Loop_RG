import CoreLean.RetainedSolutionHolder
import CoreLean.RetainedSecondOperators
import CoreLean.RetainedFluctuationPropagator
import CoreLean.RetainedFluctuationPropagatorReal
import CoreLean.RetainedFluctuationPropagatorGaugeBound
import CoreLean.RetainedDivergenceSources
import CoreLean.RetainedLinearisingOperators

/-! Physical Dirichlet operators at a current in divergence form. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex SFBounds
  SmallFieldBlocks PairConcrete BlockFormDirichlet Transports CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD

/-- The physical source norm of the two divergence fields and the
undifferentiated source. -/
def retainedDivergenceOperatorSourceNorm (V : Cfg) (w : Bp S → ℝ) (β : ℝ)
    (K : Tensors) (ψ : Scalars) (p : Forms) : ℝ :=
  landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) +
    landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ) +
    landauValueNorm w (-3) p

private theorem retained_divergence_source_norm_nonneg (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (β : ℝ) (K : Tensors) (ψ : Scalars) (p : Forms) :
    0 ≤ retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  unfold retainedDivergenceOperatorSourceNorm
  exact add_nonneg
    (add_nonneg (solution_holder_local_norm_nonneg V w hw β (-2) _ y₀)
      (solution_holder_local_norm_nonneg V w hw β (-2) _ y₀))
    (solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) p)

/-- The order-minus-two Hölder norm of the actual covariant first differences. -/
def retainedDivergenceOperatorGradientNorm (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (v : Forms) : ℝ :=
  landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2))

/-- The five physical conclusions at a retained divergence-form pair.
Both constraints and source differences use the supported Dirichlet operators. -/
def RetainedDivergenceOperatorsAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V (A : Forms) := AverageHolo.moveC U (truncD S D A)
  let J := landauDivergenceCurrent (V X) K ψ p
  let d : Data S N := ⟨fun _ => True, logM, V X, J, 1, D⟩
  let F := GsD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let Fπ := dirichletGpi S hG d
  let F₁ := dirichletG1 hG ΩD (V X) J
  let Fc := dirichletGc hG ΩD (V X) J
  let Hπ := dirichletHpi hG ΩD (V X) J
  let H₁ := dirichletH1 hG ΩD (V X) J
  let H₀ := dirichletH0 hG ΩD (V X)
  let Hc := Fc ∘ₗ QseqStar S (fun _ => True) logM (V X) ∘ₗ
    retainedLayerInverseL hG ΩD (V X) Fc
  let Fsmall := retainedSecondProjectedGreen hG ΩD (V X) J
  let Ffluct := retainedFluctuationCovariance hG ΩD (V X) J
  let E := retainedAverageWeightLoss S δ
  let EL := retainedHolderNeighbourConstant S δ
  let qQ := 32 * (N : ℝ) * CQ * E^2
  let Ns := retainedDivergenceOperatorSourceNorm (V X)
  let Ng := retainedDivergenceOperatorGradientNorm (V X)
  let Nf := landauFieldNorm (V X)
  let q₀ : Forms × Tensors × Scalars × Forms := (X, K, ψ, p)
  let Jq (q : Forms × Tensors × Scalars × Forms) :=
    landauDivergenceCurrent (V q.1) q.2.1 q.2.2.1 q.2.2.2
  let dq (q : Forms × Tensors × Scalars × Forms) : Data S N :=
    ⟨fun _ => True, logM, V q.1, Jq q, 1, D⟩
  (RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bd κ γb CT α₁ γ ∧
    (∀ f : Forms,
      AnalyticAt ℂ (fun q => dirichletGpi S hG (dq q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletDelta2 hG ΩD (V q.1) (Jq q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletG1 hG ΩD (V q.1) (Jq q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletGc hG ΩD (V q.1) (Jq q) f) q₀) ∧
    (∀ ν : Layer[ΩD] → Mat,
      AnalyticAt ℂ (fun q => dirichletHpi hG ΩD (V q.1) (Jq q) (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletH1 hG ΩD (V q.1) (Jq q) (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletH0 hG ΩD (V q.1) (extendLayerData S ν)) q₀)) ∧
  (∀ Gₛ ∈ [F, Fπ, F₁, Fc], ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w →
    ∀ K' ψ' p',
      let u := Gₛ (landauDivergenceCurrent (V X) K' ψ' p')
      Nf w u ≤ Bd * Ns w β K' ψ' p' ∧ Ng w β u ≤ Bd * Ns w β K' ψ' p') ∧
  (∀ Hₛ ∈ [Hπ, H₁, H₀, Hc], ∀ w : Bp S → ℝ, ∀ r : ℝ,
    0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      let u := Hₛ (extendLayerData S ν)
      Nf w u + Ng w β u ≤ Bd * M) ∧
  ((∀ Gₛ ∈ [Fsmall, Ffluct], ∀ w : Bp S → ℝ, ∀ r : ℝ,
    0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    ∀ K' ψ' p',
      let u := Gₛ (landauDivergenceCurrent (V X) K' ψ' p')
      Nf w u + Ng w β u ≤ Bd * Ns w β K' ψ' p') ∧
    Nf (fun _ => 1) (Fsmall J) + Nf (fun _ => 1) (Ffluct J) ≤ 6 * Bd * γ ∧
    Ng (fun _ => 1) β (Fsmall J) ≤ 3 * Bd * γ ∧
    Ng (fun _ => 1) β (Ffluct J) ≤ 3 * Bd * γ) ∧
  (∃ (k : Forms →ₗ[ℂ] Tensors) (s : Forms →ₗ[ℂ] Scalars) (m : Forms →ₗ[ℂ] Forms),
    (∀ v,
      k v = (fun i j x => Complex.I • brk (K i j x) (dirichletGaugeFunction S hG d v x)) ∧
      s v = landauDivergencePsi hG d K ψ p v ∧
      m v = (1 / 2 : ℂ) • mTilde (aC S) (V X) K ψ p J (dirichletGaugeFunction S hG d v) ∧
      dirichletDeltaPi S hG d v = landauDivergenceCurrent (V X) (k v) (s v) (m v)) ∧
    ∀ w : Bp S → ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    (∀ v : Forms, piF1 hG D v = v →
      Ns w β (k v) (s v) (m v) ≤ Nf w v ∧
      landauValueNorm w (-3) (constraintOp S (fun _ => True) logM (V X) 1 v) ≤
        qQ * landauValueNorm w (-1) v ∧
      landauLocalHolderNorm (V X) w β (-2) (fun _ : Unit =>
        RsD S hG (fun _ => True) logM (V X) 1 D (Ds1L (aC S) (V X) v)) ≤
          (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL * Ng w β v) ∧
    ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      landauValueNorm w (-3)
        (QseqStar S (fun _ => True) logM (V X)
          (retainedLayerInverseL hG ΩD (V X) Fπ (extendLayerData S ν))) ≤
        16 * (N : ℝ) * CQ * E * Bd * M)

/-- Constants are chosen before the sequence and the divergence data. -/
def RetainedDivergenceOperatorsTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κ γb CT : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κ ∧ 0 < γb ∧ 0 ≤ CT ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ cDiv Bd : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 0 < Bd ∧
    ∀ (T : SeqDom) (hL : T.L = L),
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))) (U : Config N (SequenceAverages.N0 T))
      (X : Form1 N (SequenceAverages.N0 T)) (K : Form2 N (SequenceAverages.N0 T))
      (ψ : Form0 N (SequenceAverages.N0 T)) (p : Form1 N (SequenceAverages.N0 T))
      (α₀ α₁ εp γ : ℝ),
      let P' : RetainedPropagatorCorollaryParameters T.L := hL.symm ▸ P
      let V := AverageHolo.moveC U (truncD T (T.ef ⁻¹' ΩD) X)
      0 ≤ γ → γ ≤ cDiv →
      RetainedPairBackgroundSetting (S := T) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
      (10 * T.L ^ T.mM < T.L ^ T.mT ∨
        (P'.size.m_sf ≤ T.mM ∧ ∃ u : Site (SequenceAverages.N0 T) → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedPairDivergenceWitness (S := T) G V (landauDivergenceCurrent (S := T) V K ψ p)
        β γ K ψ p →
      RetainedDivergenceOperatorsAt (S := T) hG ΩD U X K ψ p P'.rate
        (retainedGlobalBoundConstant T P'.rate (P'.coefficient N)) θ Bd κ γb CT α₁ β γ CQ

/-- Convert the dimensionless S6 witnesses to the unweighted physical
local norm, including the single-site case. -/
theorem retained_divergence_operator_local_of_scaled {ι : Type} [Finite ι]
    (V : Cfg) (β γ : ℝ) (f : ι → Fine → Mat)
    (h : ∀ y, LocalHolder S.toDomSeq V y (fun i => (aC S)^2 • f i) β γ) :
    landauLocalHolderNorm V (fun _ => 1) β (-2) f ≤ γ := by
  choose A H hA hH hTotal hVal hDiff using h
  let a := a0 S
  have ha : 0 < a := a0_pos S
  have hA0 (y : Bp S) : 0 ≤ A y.1 / a^2 := div_nonneg (hA y.1) (sq_nonneg _)
  have hH0 (y : Bp S) : 0 ≤ H y.1 / a^2 := div_nonneg (hH y.1) (sq_nonneg _)
  have hNorm : ‖aC S‖ = a := by
    change ‖(a : ℂ)‖ = a
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  apply retained_local_holder_norm_le V (fun _ => 1) (fun _ => zero_le_one) β (-2) f
    (fun y => A y.1 / a^2) (fun y => H y.1 / a^2) γ hA0 hH0
  · intro y i x hx
    have hh := hVal y.1 x hx i
    change ‖(aC S)^2 • f i x‖ ≤ A y.1 at hh
    rw [norm_smul, norm_pow, hNorm] at hh
    exact (le_div_iff₀ (pow_pos ha 2)).2 ((mul_comm _ _).le.trans hh)
  · intro y i x x' path hx hx' hne hLen hPath
    have hh := hDiff y.1 x x' path hx hx' hPath (Transports.d1_pos hne) hLen i
    change ‖Ad (V.hol path) ((aC S)^2 • f i x') - (aC S)^2 • f i x‖ ≤ _ at hh
    rw [Ad_smul, ← smul_sub, norm_smul, norm_pow, hNorm] at hh
    have hle := (le_div_iff₀ (pow_pos ha 2)).2 ((mul_comm _ _).le.trans hh)
    change ‖Ad (V.hol path) (f i x') - f i x‖ ≤
      H y.1 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.toDomSeq.sc y.1)^β / a^2 at hle
    exact hle.trans_eq (by unfold aB; ring)
  · intro y
    have hh := hTotal y.1
    change (S.L : ℝ)^(2 * S.toDomSeq.sc y.1) * (A y.1 + H y.1) ≤ γ at hh
    change 1 * (a * aB S y)^(-(-2 : ℝ)) * (A y.1 / a^2 + H y.1 / a^2) ≤ γ
    rw [one_mul, neg_neg, Real.rpow_two]
    calc
      _ = (S.L : ℝ)^(2 * S.toDomSeq.sc y.1) * (A y.1 + H y.1) := by
        unfold aB
        rw [mul_comm 2 _, pow_mul]
        field_simp [ha.ne']
      _ ≤ _ := hh

/-- Each of the three physical source terms of the second entry has
bound γ at unit weight. -/
theorem retained_divergence_operator_current_components {G : GaugeGroup N} (V : Cfg) (J : Forms)
    (β γ : ℝ) (K : Tensors) (ψ : Scalars) (p : Forms)
    (h : RetainedPairDivergenceWitness G V J β γ K ψ p) :
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ ∧
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => ψ) ≤ γ ∧
    landauValueNorm (fun _ => 1) (-3) p ≤ γ := by
  obtain ⟨_, _, _, _, _, hK, hψ, hp⟩ := h
  have hK' := retained_divergence_operator_local_of_scaled V β γ
    (fun i : Fin 4 × Fin 4 => K i.1 i.2) hK
  have hψ' := retained_divergence_operator_local_of_scaled V β γ (fun _ : Unit => ψ) hψ
  have hp' : landauValueNorm (fun _ => 1) (-3) p ≤ γ := by
    apply landauValueNorm_le
    intro i x
    simp only [landauSiteWeight, one_mul, neg_neg]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hp i x
  exact ⟨hK', hψ', hp'⟩

theorem retained_divergence_operator_current_bound {G : GaugeGroup N} (V : Cfg) (J : Forms)
    (β γ : ℝ) (K : Tensors) (ψ : Scalars) (p : Forms)
    (h : RetainedPairDivergenceWitness G V J β γ K ψ p) :
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K ψ p ≤ 3 * γ := by
  obtain ⟨hK, hψ, hp⟩ := retained_divergence_operator_current_components V J β γ K ψ p h
  exact (add_le_add (add_le_add hK hψ) hp).trans_eq (by ring)

/-- The uncorrected vector Green estimate on the actual physical
divergence source, before any contraction is applied. -/
theorem retained_divergence_operator_uncorrected_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {β EL Bg Bh Bph : ℝ}
    (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh)
    (hSources : RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    (∀ p : Forms, landauFieldNorm V w (F p) ≤ Bg * landauValueNorm w (-3) p) →
    ∀ K ψ p,
      landauFieldNorm V w (F (landauDivergenceCurrent V K ψ p)) ≤
        80 * (S.L : ℝ)^2 * EL * (Bg + Bh) * retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  intro F hF K ψ p
  let C := 80 * (S.L : ℝ)^2 * EL * (Bg + Bh)
  let x := landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2)
  let y := landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)
  let z := landauValueNorm w (-3) p
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hx : 0 ≤ x := solution_holder_local_norm_nonneg V w hw β (-2) _ y₀
  have hz : 0 ≤ z := solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) p
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hC₀ : 3 * (Bg + Bh) ≤ C := by
    have hh : 3 ≤ 80 * ((S.L : ℝ)^2 * EL) :=
      (by norm_num : (3 : ℝ) ≤ 80).trans
        (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 80)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hEL))
    have hEq : (80 : ℝ) * ((S.L : ℝ)^2 * EL) = 80 * (S.L : ℝ)^2 * EL := by ring
    rw [hEq] at hh
    exact mul_le_mul_of_nonneg_right hh (add_nonneg hBg hBh)
  have hCB : Bg ≤ C := by
    have hh := le_mul_of_one_le_left (add_nonneg hBg hBh) (by norm_num : (1 : ℝ) ≤ 3)
    exact ((le_add_of_nonneg_right hBh).trans hh).trans hC₀
  obtain ⟨hK, hψ⟩ := hSources.vector K ψ
  change landauFieldNorm V w (F (Ds2 (aC S) V K + D0L (aC S) V ψ + p)) ≤ _
  rw [map_add, map_add]
  have hW (z : Bp S) := (hw z).le
  refine (landauFieldNorm_add_le V w hW _ _).trans ?_
  refine (add_le_add (landauFieldNorm_add_le V w hW _ _) (hF p)).trans ?_
  have hX := hK.trans (mul_le_mul_of_nonneg_right hC₀ hx)
  have hZ := mul_le_mul_of_nonneg_right hCB hz
  exact (add_le_add (add_le_add hX hψ) hZ).trans_eq (by
    dsimp only [retainedDivergenceOperatorSourceNorm, C, x, y, z]; ring)

/-- The constraint bound of clause (v), with the full layer averaging
and its physical inverse-square layer multiplier. -/
theorem retained_divergence_operator_constraint_bound {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) {δ CQ : ℝ} (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w) (v : Forms) :
    landauValueNorm w (-3) (constraintOp S (fun _ => True) logM V 1 v) ≤
      retainedAverageEntryConstant (N := N) S δ CQ * landauValueNorm w (-1) v := by
  let Q := Qseq S (fun _ => True) logM V
  let η := landauValueNorm w (-1) v
  let E := retainedAverageWeightLoss S δ
  let μ (c : LBond S) : Mat := (((c.ac : ℝ) : ℂ)^2)⁻¹ • Q v c
  have hη : 0 ≤ η := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) (-1) v
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  have hB := (hAvg.weighted_bounds w hw (-1) (by norm_num)).1 v η hη
    (fun i x => landauValue_sample_le w (-1) v i x)
  have hμ (c : LBond S) : retainedAverageLayerWeight S w (-3) c * ‖μ c‖ ≤ 2 * E * η := by
    have ha := c.ac_pos
    change w (layerInitialCenter c) * c.ac^(-(-3 : ℝ)) *
      ‖(((c.ac : ℝ) : ℂ)^2)⁻¹ • Q v c‖ ≤ _
    rw [neg_neg, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hEq : c.ac^(3 : ℝ) * (c.ac^2)⁻¹ = c.ac^(-(-1 : ℝ)) := by
      rw [neg_neg, Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [ha.ne']
    calc
      _ = w (layerInitialCenter c) * (c.ac^(3 : ℝ) * (c.ac^2)⁻¹) * ‖Q v c‖ := by ring
      _ ≤ _ := by rw [hEq]; exact hB c
  have hA := (hAvg.weighted_bounds w hw (-3) (by norm_num)).2 μ (2 * E * η)
    (by positivity) hμ
  apply landauValueNorm_le
  intro i x
  change retainedAverageFineWeight S w (-3) x *
    ‖QseqStar S (fun _ => True) logM V (fun c => (1 * (((c.ac : ℝ) : ℂ)^2)⁻¹) • Q v c) i x‖ ≤ _
  simp only [one_mul]
  exact (hA i x).trans_eq (by dsimp only [retainedAverageEntryConstant, E]; ring)

/-- The contraction estimate acts on the uncorrected Green response,
so it applies to the full divergence source without a bondwise bound. -/
theorem retained_divergence_corrected_green_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hBase : RetainedPropagatorInvertible hG ΩD V)
    (C : Module.End ℂ Forms) {b γ β B : ℝ}
    (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hSmall : b * γ ≤ 1 / 2)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    (∀ A : Forms, P A = A →
      landauFieldNorm V w (F (C A)) ≤ b * γ * landauFieldNorm V w A) →
    (∀ K ψ p, landauFieldNorm V w (F (landauDivergenceCurrent V K ψ p)) ≤
      B * retainedDivergenceOperatorSourceNorm V w β K ψ p) →
    ∀ K ψ p, landauFieldNorm V w (cinv P (T - C) (landauDivergenceCurrent V K ψ p)) ≤
      2 * B * retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  intro D P T F hContract hF K ψ p
  have hResponse := (retained_pair_green_response_of_contraction hG V hBase C hb hγ hSmall
    w hw hContract).2 (landauDivergenceCurrent V K ψ p)
  exact hResponse.1.trans ((mul_le_mul_of_nonneg_left (hF K ψ p) (by norm_num)).trans_eq (by ring))

/-- The exact supported equation satisfied by a compressed Green
response with a physical correction. -/
theorem retained_divergence_corrected_green_equation {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (C : Module.End ℂ Forms) (f : Forms) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    IsUnit (ckern P (T - C)) →
    let v := cinv P (T - C) f
    P v = v ∧ P (T v) = P (f + C v) := by
  intro D P T hUnit v
  have hv : P v = v := P_cinv (P := P) (T := T - C) (piF1_idem hG D) f
  have h := P_T_cinv (piF1_idem hG D) hUnit f
  change P (T v - C v) = P f at h
  rw [map_sub, sub_eq_iff_eq_add] at h
  rw [map_add]
  exact ⟨hv, h⟩

/-- The layer inverse followed by the actual adjoint average satisfies
the weighted source bound used both in (iii) and (v). -/
theorem retained_divergence_operator_adjoint_average_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (F : Module.End ℂ Forms) {δ θ CQ Bd : ℝ}
    (hRate : θ / 2 ≤ δ / 8) (hBd : 0 ≤ Bd)
    (hAvg : RetainedAverageWeighted S hG V δ CQ) (hInv : RetainedPairBlockInverse hG ΩD V F θ Bd) :
    ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
      ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
        landauValueNorm w (-3) (QseqStar S (fun _ => True) logM V
          (retainedLayerInverseL hG ΩD V F (extendLayerData S ν))) ≤
          16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ * Bd * M :=
  retained_pair_adjoint_average_inverse_bound hG V F hRate hBd hAvg hInv

/-- The local weighted Hölder norm obeys the triangle inequality in
the subtraction form used for projected Green responses. -/
theorem retained_divergence_local_norm_sub_le {ι : Type} [Finite ι]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ)
    (f g : ι → Fine → Mat) :
    landauLocalHolderNorm V w β σ (f - g) ≤
      landauLocalHolderNorm V w β σ f + landauLocalHolderNorm V w β σ g := by
  choose A H hA hH hTot hVal hDiff using fun y => local_box_envelopes V w hw β σ f y
  choose B I hB hI hTot' hVal' hDiff' using fun y => local_box_envelopes V w hw β σ g y
  refine retained_local_holder_norm_le V w (fun y => (hw y).le) β σ (f - g)
    (fun y => A y + B y) (fun y => H y + I y) _ (fun y => add_nonneg (hA y) (hB y))
    (fun y => add_nonneg (hH y) (hI y)) ?_ ?_ ?_
  · intro y i x hx
    exact (norm_sub_le (f i x) (g i x)).trans (add_le_add (hVal y i x hx) (hVal' y i x hx))
  · intro y i x x' γ hx hx' hne hd hp
    change ‖Ad (V.hol γ) (f i x' - g i x') - (f i x - g i x)‖ ≤ _
    rw [Ad_sub, show (Ad (V.hol γ) (f i x') - Ad (V.hol γ) (g i x')) - (f i x - g i x) =
      (Ad (V.hol γ) (f i x') - f i x) - (Ad (V.hol γ) (g i x') - g i x) by abel, mul_add]
    exact (norm_sub_le _ _).trans
      (add_le_add (hDiff y i x x' γ hx hx' hne hd hp) (hDiff' y i x x' γ hx hx' hne hd hp))
  · intro y
    let a := a0 S * aB S y
    have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
    change w y * a^(-σ) * ((A y + B y) + (H y + I y)) ≤ _
    calc
      _ = a^(-σ) * (w y * (A y + H y) + w y * (B y + I y)) := by ring
      _ ≤ a^(-σ) * (a^σ * landauLocalHolderNorm V w β σ f +
          a^σ * landauLocalHolderNorm V w β σ g) :=
        mul_le_mul_of_nonneg_left (add_le_add (hTot y) (hTot' y)) (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_add, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

private theorem retained_divergence_local_norm_neg {ι : Type} [Finite ι]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) (f : ι → Fine → Mat) :
    landauLocalHolderNorm V w β σ (-f) = landauLocalHolderNorm V w β σ f := by
  have h (A B : Mat) : ‖(-A) - (-B)‖ = ‖A - B‖ := by
    rw [show (-A) - (-B) = -(A - B) by abel, norm_neg]
  simp only [landauLocalHolderNorm, Pi.neg_apply, norm_neg, Ad_neg, h]

private theorem retained_divergence_local_norm_add_le {ι : Type} [Finite ι]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ)
    (f g : ι → Fine → Mat) :
    landauLocalHolderNorm V w β σ (f + g) ≤
      landauLocalHolderNorm V w β σ f + landauLocalHolderNorm V w β σ g := by
  simpa only [sub_neg_eq_add, retained_divergence_local_norm_neg V w hw β σ g] using
    retained_divergence_local_norm_sub_le V w hw β σ f (-g)

/-- Sum of the field and first-difference Hölder norms used for
minimisers and projected Green operators. -/
def retainedDivergenceOperatorResponseNorm (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (v : Forms) : ℝ :=
  landauFieldNorm V w v + retainedDivergenceOperatorGradientNorm V w β v

theorem retained_divergence_response_norm_sub_le (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (β : ℝ) (f g : Forms) :
    retainedDivergenceOperatorResponseNorm V w β (f - g) ≤
      retainedDivergenceOperatorResponseNorm V w β f + retainedDivergenceOperatorResponseNorm V w β g := by
  have hG : retainedDivergenceOperatorGradientNorm V w β (f - g) ≤
      retainedDivergenceOperatorGradientNorm V w β f + retainedDivergenceOperatorGradientNorm V w β g := by
    unfold retainedDivergenceOperatorGradientNorm
    have h : (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 ((f - g) i.2)) =
        (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (f i.2)) -
        (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (g i.2)) := by
      funext i x
      exact Dfw_sub' (aC S) V i.1 (f i.2) (g i.2) x
    rw [h]
    exact retained_divergence_local_norm_sub_le V w hw β (-2) _ _
  have hF := landauFieldNorm_sub_le V w (fun y => (hw y).le) f g
  unfold retainedDivergenceOperatorResponseNorm
  linarith only [hF, hG]

/-- The weighted layer projection of the second Green response. -/
theorem retained_divergence_second_projection_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J : Forms) {δ θ CQ β B Bc : ℝ}
    (hRate : θ / 2 ≤ δ / 8) (hB : 0 ≤ B) (hBc : 0 ≤ Bc)
    (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (w : Bp S → ℝ) {r : ℝ} (hr : 0 ≤ r) (hrθ : r ≤ θ / 2) (hw : landauWeightOfRate r w) :
    let F := dirichletGc hG ΩD V J
    let H := F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F
    (∀ K ψ p, retainedDivergenceOperatorResponseNorm V w β (F (landauDivergenceCurrent V K ψ p)) ≤
      B * retainedDivergenceOperatorSourceNorm V w β K ψ p) →
    (∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      retainedDivergenceOperatorResponseNorm V w β (H (extendLayerData S ν)) ≤ Bc * M) →
    ∀ K ψ p,
      retainedDivergenceOperatorResponseNorm V w β
        (retainedSecondProjectedGreen hG ΩD V J (landauDivergenceCurrent V K ψ p)) ≤
        B * (1 + 2 * retainedAverageWeightLoss S δ * Bc) *
          retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  intro F H hF hH K ψ p
  let v := F (landauDivergenceCurrent V K ψ p)
  let Q := Qseq S (fun _ => True) logM V
  let ν (c : Layer[ΩD]) := Q v c.val
  let E := retainedAverageWeightLoss S δ
  let M := B * retainedDivergenceOperatorSourceNorm V w β K ψ p
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hGrad : 0 ≤ retainedDivergenceOperatorGradientNorm V w β v :=
    solution_holder_local_norm_nonneg V w hw.1 β (-2) _ y₀
  have hM : 0 ≤ M :=
    (add_nonneg (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v) hGrad).trans (hF K ψ p)
  have hν (c : Layer[ΩD]) : retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖ ≤ 2 * E * M := by
    have hw' := retained_pair_weight_mono (hrθ.trans hRate) hw
    apply (hAvg.weighted_bounds w hw' (-1) (by norm_num)).1 v M hM _ c.val
    intro i x
    exact (landauValue_sample_le w (-1) v i x).trans
      ((le_max_left _ _).trans ((le_add_of_nonneg_right hGrad).trans (hF K ψ p)))
  have hL : RetainedPairLayerBound ΩD w (-1) ν (2 * E * M) := hν
  have hH' := hH ν (2 * E * M) (by dsimp only [E, retainedAverageWeightLoss]; positivity) hL
  have hSame : retainedLayerInverseL hG ΩD V F (Q v) =
      retainedLayerInverseL hG ΩD V F (extendLayerData S ν) := by
    funext c
    rw [retainedLayerInverseL_apply, retainedLayerInverseL_apply]
    have hRow : (fun p : Layer[ΩD] => extendLayerData S ν p.val) = ν := by
      funext p
      simp only [extendLayerData, dite_eq_left p.property]
    rw [hRow]
  have hEq : retainedSecondProjectedGreen hG ΩD V J (landauDivergenceCurrent V K ψ p) =
      v - H (extendLayerData S ν) := by
    change v - F (QseqStar S (fun _ => True) logM V (retainedLayerInverseL hG ΩD V F (Q v))) = _
    rw [hSame]
    rfl
  rw [hEq]
  refine (retained_divergence_response_norm_sub_le V w hw.1 β _ _).trans ?_
  exact (add_le_add (hF K ψ p) hH').trans_eq (by dsimp only [M, E]; ring)

/-- The physical divergence current is analytic in its three sources
and in the supported complex perturbation. -/
theorem retained_divergence_operator_current_analytic (U : Cfg) (D : Set Fine)
    (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms) :
    let E := Forms × Tensors × Scalars × Forms
    let V (q : E) := AverageHolo.moveC U (truncD S D q.1)
    AnalyticAt ℂ (fun q : E => landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2)
      (X, K, ψ, p) := by
  intro E V
  let q₀ : E := (X, K, ψ, p)
  have hX : AnalyticAt ℂ (Prod.fst : E → Forms) q₀ := analyticAt_fst
  have hR : AnalyticAt ℂ (Prod.snd : E → Tensors × Scalars × Forms) q₀ := analyticAt_snd
  have hK : AnalyticAt ℂ (fun q : E => q.2.1) q₀ := analyticAt_fst.comp hR
  have hTail : AnalyticAt ℂ (fun q : E => q.2.2) q₀ := analyticAt_snd.comp hR
  have hψ : AnalyticAt ℂ (fun q : E => q.2.2.1) q₀ := analyticAt_fst.comp hTail
  have hp : AnalyticAt ℂ (fun q : E => q.2.2.2) q₀ := analyticAt_snd.comp hTail
  have hV (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun q : E => (V q i x : Mat)) q₀ := by
    have h := BlockFormDirichlet.LayerBump.truncated_moveC_analyticAt S D U X i x
    exact h.fun_comp_of_eq hX rfl
  have hD : AnalyticAt ℂ (fun q : E => Ds2 (aC S) (V q) q.2.1) q₀ := by
    refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
    change AnalyticAt ℂ (fun q : E =>
      ∑ j, if j ≠ i then Dbw (aC S) (V q) j (q.2.1 j i) x else 0) q₀
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    by_cases hj : j = i
    · simpa only [hj, ne_self_iff_false, ite_false] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Mat)) q₀)
    · simp only [ite_eq_left hj]
      exact Dbw_analyticAt_of_links (aC S) hV
        (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK j) i)) j x
  exact (hD.add (D0L_background_analyticAt hV hψ)).add hp

/-- Compose the checked pair analyticity with the physical current
formed from the complex perturbation and its three divergence fields. -/
theorem retained_divergence_operator_joint_analytic {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κ γb CT α₁ γ : ℝ} :
    let E := Forms × Tensors × Scalars × Forms
    let q₀ : E := (X, K, ψ, p)
    let D := S.ef ⁻¹' ΩD
    let V (A : Forms) := AverageHolo.moveC U (truncD S D A)
    let Jq (q : E) := landauDivergenceCurrent (V q.1) q.2.1 q.2.2.1 q.2.2.2
    let d (q : E) : Data S N := ⟨fun _ => True, logM, V q.1, Jq q, 1, D⟩
    RetainedPairOperatorsAt hG ΩD U X (Jq q₀) δ Bg θ Bd κ γb CT α₁ γ →
    (∀ f : Forms,
      AnalyticAt ℂ (fun q => dirichletGpi S hG (d q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletDelta2 hG ΩD (V q.1) (Jq q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletG1 hG ΩD (V q.1) (Jq q) f) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletGc hG ΩD (V q.1) (Jq q) f) q₀) ∧
    (∀ ν : Layer[ΩD] → Mat,
      AnalyticAt ℂ (fun q => dirichletHpi hG ΩD (V q.1) (Jq q) (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletH1 hG ΩD (V q.1) (Jq q) (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q => dirichletH0 hG ΩD (V q.1) (extendLayerData S ν)) q₀) := by
  intro E q₀ D V Jq d hPair
  let φ (q : E) : Forms × Forms := (q.1, Jq q)
  have hJ : AnalyticAt ℂ Jq q₀ := retained_divergence_operator_current_analytic U D X K ψ p
  have hφ : AnalyticAt ℂ φ q₀ := analyticAt_fst.prod hJ
  have compose {g : Forms × Forms → Forms} (hg : AnalyticAt ℂ g (X, Jq q₀)) :
      AnalyticAt ℂ (fun q : E => g (q.1, Jq q)) q₀ :=
    hg.fun_comp_of_eq (f := φ) hφ rfl
  obtain ⟨_, _, _, _, hF, hH, _⟩ := hPair.1
  constructor
  · intro f
    obtain ⟨hπ, h₂, h₁, hc⟩ := hF f
    have hhπ := compose hπ
    have hh₂ := compose h₂
    have hh₁ := compose h₁
    have hhc := compose hc
    exact ⟨hhπ, hh₂, hh₁, hhc⟩
  · intro ν
    obtain ⟨hπ, h₁, h₀⟩ := hH ν
    have hhπ := compose hπ
    have hh₁ := compose h₁
    have hh₀ := compose h₀
    exact ⟨hhπ, hh₁, hh₀⟩

/-- The retained fluctuation covariance written with the physical
gradient, remainder, and retained layer data of its Green response. -/
theorem retained_divergence_fluctuation_formula {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J f : Forms) :
    let D := S.ef ⁻¹' ΩD
    let F := dirichletG1 hG ΩD V J
    let v := F f
    let R := RsD S hG (fun _ => True) logM V 1 D
    let ψ := R (Ds1L (aC S) V v)
    let ν (c : Layer[ΩD]) := Qseq S (fun _ => True) logM V v c.val
    (∀ c, ν c ∈ G.lieC) →
    retainedFluctuationCovariance hG ΩD V J f =
      v - F (D0L (aC S) V ψ) - dirichletH1 hG ΩD V J (extendLayerData S ν) := by
  intro D F v R ψ ν hLie
  let P := piF1 hG D
  let P₀ := piF0 hG D
  let F₀ := Gp S hG (fun _ => True) logM V 1 D
  let Q₀ := Qpseq S (fun _ => True) logM V
  let Qs₀ := QpseqStar S (fun _ => True) logM V
  have hv : P v = v := P_cinv (P := P) (T := dirichletG1Operator hG ΩD V J)
    (piF1_idem hG D) f
  have hQ : retainedFluctuationQ hG ΩD V v = extendLayerData S ν := by
    unfold retainedFluctuationQ
    simp only [LinearMap.comp_apply, retainedLayerExtendL_eq]
    change extendLayerData S (piFun hG (retainedLayerBonds S ΩD)
      (retainedLayerRestrictL ΩD (Qseq S (fun _ => True) logM V (P v)))) = extendLayerData S ν
    rw [hv]
    congr 1
    funext c
    exact RelativeAverage.piProj_self hG (hLie c)
  have hR : R (retainedFluctuationDs hG ΩD V v) = ψ := by
    change R (P₀ (Ds1L (aC S) V (P v))) = _
    rw [hv]
    exact retainedFluctuation_RsD_piF0 hG ΩD V (Ds1L (aC S) V v)
  have hψ : P₀ ψ = ψ := by
    let g := Ds1L (aC S) V v
    have hX : P₀ (Xop (piB S hG D) F₀ Q₀ Qs₀ g) =
        Xop (piB S hG D) F₀ Q₀ Qs₀ g := by
      rw [Xop_apply]
      exact (Gp_supp S hG V 1 D _ _ _).1
    change P₀ (P₀ g - Xop (piB S hG D) F₀ Q₀ Qs₀ g) =
      P₀ g - Xop (piB S hG D) F₀ Q₀ Qs₀ g
    rw [map_sub, piF0_idem, hX]
  have hD : F (retainedFluctuationD hG ΩD V ψ) = F (D0L (aC S) V ψ) := by
    change F (P (D0L (aC S) V (P₀ ψ))) = _
    rw [hψ]
    exact cinv_P (P := P) (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG D) _
  change v - F (retainedFluctuationD hG ΩD V (R (retainedFluctuationDs hG ΩD V v))) -
    dirichletH1 hG ΩD V J (retainedFluctuationQ hG ΩD V v) = _
  rw [hR, hQ, hD]

private theorem retained_divergence_local_norm_zero {ι : Type} [Finite ι]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) :
    landauLocalHolderNorm V w β σ (0 : ι → Fine → Mat) = 0 := by
  apply le_antisymm
  · apply retained_local_holder_norm_le V w (fun y => (hw y).le) β σ (0 : ι → Fine → Mat)
      (fun _ => 0) (fun _ => 0) 0 (fun _ => le_rfl) (fun _ => le_rfl)
    · intros
      simp
    · intros
      simp [Ad]
    · intros
      norm_num
  · exact solution_holder_local_norm_nonneg V w hw β σ _
      ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩

private theorem retained_divergence_value_norm_zero (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (σ : ℝ) :
    landauValueNorm w σ (0 : Forms) = 0 := by
  exact le_antisymm (landauValueNorm_le w σ _ (fun _ _ => by simp))
    (solution_holder_norm_nonneg w (fun y => (hw y).le) σ _)

/-- Transfer the Green and minimiser Hölder bounds to the actual
fluctuation covariance, using the bound on R applied to the divergence. -/
theorem retained_divergence_fluctuation_projection_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J : Forms) {δ θ CQ β B BH BR : ℝ}
    (hRate : θ / 2 ≤ δ / 8) (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hBR : 0 ≤ BR)
    (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (w : Bp S → ℝ) {r : ℝ} (hr : 0 ≤ r) (hrθ : r ≤ θ / 2) (hw : landauWeightOfRate r w) :
    let D := S.ef ⁻¹' ΩD
    let F := dirichletG1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 D
    let H := dirichletH1 hG ΩD V J
    (∀ f, ∀ c : Layer[ΩD], Qseq S (fun _ => True) logM V (F f) c.val ∈ G.lieC) →
    (∀ K ψ p, retainedDivergenceOperatorResponseNorm V w β (F (landauDivergenceCurrent V K ψ p)) ≤
      B * retainedDivergenceOperatorSourceNorm V w β K ψ p) →
    (∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      retainedDivergenceOperatorResponseNorm V w β (H (extendLayerData S ν)) ≤ BH * M) →
    (∀ v, piF1 hG D v = v →
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (Ds1L (aC S) V v)) ≤
      BR * retainedDivergenceOperatorGradientNorm V w β v) →
    ∀ K ψ p, retainedDivergenceOperatorResponseNorm V w β
      (retainedFluctuationCovariance hG ΩD V J (landauDivergenceCurrent V K ψ p)) ≤
        B * (1 + B * BR + 2 * retainedAverageWeightLoss S δ * BH) *
          retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  intro D F R H hLie hF hH hR K ψ p
  let f := landauDivergenceCurrent V K ψ p
  let v := F f
  let Q := Qseq S (fun _ => True) logM V
  let ν (c : Layer[ΩD]) := Q v c.val
  let E := retainedAverageWeightLoss S δ
  let M := B * retainedDivergenceOperatorSourceNorm V w β K ψ p
  let ψ' := R (Ds1L (aC S) V v)
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hGrad : 0 ≤ retainedDivergenceOperatorGradientNorm V w β v :=
    solution_holder_local_norm_nonneg V w hw.1 β (-2) _ y₀
  have hVal : 0 ≤ landauFieldNorm V w v := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v
  have hM : 0 ≤ M := (add_nonneg hVal hGrad).trans (hF K ψ p)
  have hν (c : Layer[ΩD]) : retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖ ≤ 2 * E * M := by
    have hw' := retained_pair_weight_mono (hrθ.trans hRate) hw
    apply (hAvg.weighted_bounds w hw' (-1) (by norm_num)).1 v M hM _ c.val
    intro i x
    exact (landauValue_sample_le w (-1) v i x).trans
      ((le_max_left _ _).trans ((le_add_of_nonneg_right hGrad).trans (hF K ψ p)))
  have hH' := hH ν (2 * E * M) (by unfold E retainedAverageWeightLoss; positivity) hν
  have hZero : landauDivergenceCurrent V (0 : Tensors) ψ' 0 = D0L (aC S) V ψ' := by
    funext i x
    simp [landauDivergenceCurrent, Ds2, Dbw, Ad, D0, D0L]
  have hψ := hF 0 ψ' 0
  rw [hZero] at hψ
  unfold retainedDivergenceOperatorSourceNorm at hψ
  change retainedDivergenceOperatorResponseNorm V w β (F (D0L (aC S) V ψ')) ≤
    B * (landauLocalHolderNorm V w β (-2) (0 : Fin 4 × Fin 4 → Scalars) +
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ') + landauValueNorm w (-3) 0) at hψ
  rw [retained_divergence_local_norm_zero V w hw.1 β (-2),
    retained_divergence_value_norm_zero w hw.1 (-3), zero_add, add_zero] at hψ
  have hv : piF1 hG D v = v := P_cinv (piF1_idem hG D) f
  have hFψ : retainedDivergenceOperatorResponseNorm V w β (F (D0L (aC S) V ψ')) ≤ B * (BR * M) :=
    hψ.trans (mul_le_mul_of_nonneg_left ((hR v hv).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hVal).trans (hF K ψ p)) hBR)) hB)
  have hEq := retained_divergence_fluctuation_formula hG ΩD V J f (hLie f)
  rw [hEq]
  refine (retained_divergence_response_norm_sub_le V w hw.1 β _ _).trans ?_
  refine (add_le_add (retained_divergence_response_norm_sub_le V w hw.1 β _ _) hH').trans ?_
  exact (add_le_add (add_le_add (hF K ψ p) hFψ) le_rfl).trans_eq (by dsimp only [M, E]; ring)

private theorem retained_divergence_local_norm_of_selection {ι κ η : Type}
    [Finite ι] [Finite κ] [Finite η]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ)
    (f : ι → Scalars) (g : κ → Scalars) (h : η → Scalars)
    (hSelect : ∀ i, (∃ k, f i = g k) ∨ ∃ k, f i = h k) :
    landauLocalHolderNorm V w β σ f ≤
      landauLocalHolderNorm V w β σ g + landauLocalHolderNorm V w β σ h := by
  choose A D hA hD hTot hVal hDiff using fun y => local_box_envelopes V w hw β σ g y
  choose B I hB hI hTot' hVal' hDiff' using fun y => local_box_envelopes V w hw β σ h y
  refine retained_local_holder_norm_le V w (fun y => (hw y).le) β σ f
    (fun y => A y + B y) (fun y => D y + I y) _ (fun y => add_nonneg (hA y) (hB y))
    (fun y => add_nonneg (hD y) (hI y)) ?_ ?_ ?_
  · intro y i x hx
    rcases hSelect i with ⟨k, he⟩ | ⟨k, he⟩
    · rw [he]
      exact (hVal y k x hx).trans (le_add_of_nonneg_right (hB y))
    · rw [he]
      exact (hVal' y k x hx).trans (le_add_of_nonneg_left (hA y))
  · intro y i x x' γ hx hx' hne hd hp
    have ht : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    rcases hSelect i with ⟨k, he⟩ | ⟨k, he⟩
    · rw [he]
      exact (hDiff y k x x' γ hx hx' hne hd hp).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hI y)) ht)
    · rw [he]
      exact (hDiff' y k x x' γ hx hx' hne hd hp).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hD y)) ht)
  · intro y
    let a := a0 S * aB S y
    have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
    change w y * a^(-σ) * ((A y + B y) + (D y + I y)) ≤ _
    calc
      _ = a^(-σ) * (w y * (A y + D y) + w y * (B y + I y)) := by ring
      _ ≤ a^(-σ) * (a^σ * landauLocalHolderNorm V w β σ g +
          a^σ * landauLocalHolderNorm V w β σ h) :=
        mul_le_mul_of_nonneg_left (add_le_add (hTot y) (hTot' y)) (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_add, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Rewrite the physical tensor divergence and scalar gradient as the
four backward sources of the solution Hölder estimate. -/
theorem retained_divergence_operator_backward_sources (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β EL : ℝ) (hEL : 1 ≤ EL)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    (hTranslate : ∀ μ, landauLocalHolderNorm V w β (-2)
      (fun _ : Unit => retainedDivergenceTranslate V μ ψ) ≤
      20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)) :
    ∃ J : Fin 4 → Forms,
      physicalVectorDivergence false (aC S) V J + p = landauDivergenceCurrent V K ψ p ∧
      (∑ κ, landauLocalHolderNorm V w β (-2) (J κ)) + landauValueNorm w (-3) p ≤
        80 * (S.L : ℝ)^2 * EL * retainedDivergenceOperatorSourceNorm V w β K ψ p := by
  classical
  let φ (μ : Fin 4) := retainedDivergenceTranslate V μ ψ
  let J (κ μ : Fin 4) : Scalars := if κ = μ then φ μ else K κ μ
  refine ⟨J, ?_, ?_⟩
  · funext μ x
    simp only [landauDivergenceCurrent, Pi.add_apply, physicalVectorDivergence_apply]
    congr 1
    change (∑ κ, Dbw (aC S) V κ (J κ μ) x) =
      (∑ κ, if κ ≠ μ then Dbw (aC S) V κ (K κ μ) x else 0) + Dfw (aC S) V μ ψ x
    rw [retained_divergence_translate_identity (S := S) V μ ψ]
    have hSingle : (∑ κ : Fin 4, if κ = μ then Dbw (aC S) V μ (φ μ) x else 0) =
        Dbw (aC S) V μ (φ μ) x := by simp
    rw [← hSingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : κ = μ
    · subst κ
      simp [J]
    · simp [J, h]
  · let A := landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2)
    let B := landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)
    let C := 20 * (S.L : ℝ)^2 * EL
    let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have hA : 0 ≤ A := solution_holder_local_norm_nonneg V w hw β (-2) _ y₀
    have hP : 0 ≤ landauValueNorm w (-3) p :=
      solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) p
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hC : 1 ≤ C := by
      unfold C
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)) hEL
    have hRow (κ : Fin 4) : landauLocalHolderNorm V w β (-2) (J κ) ≤ A + C * B := by
      refine (retained_divergence_local_norm_of_selection V w hw β (-2) (J κ)
        (fun i : Fin 4 × Fin 4 => K i.1 i.2) (fun _ : Unit => φ κ) ?_).trans
        (add_le_add_right (hTranslate κ) A)
      intro μ
      by_cases he : κ = μ
      · exact Or.inr ⟨(), by simp [J, he]⟩
      · exact Or.inl ⟨(κ, μ), by simp [J, he]⟩
    calc
      _ ≤ (∑ κ : Fin 4, (A + C * B)) + landauValueNorm w (-3) p :=
        add_le_add_left (Finset.sum_le_sum fun κ _ => hRow κ) _
      _ = 4 * A + 4 * C * B + landauValueNorm w (-3) p := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ (4 * C) * A + (4 * C) * B + (4 * C) * landauValueNorm w (-3) p := by
        have h4 : (4 : ℝ) ≤ 4 * C := le_mul_of_one_le_right (by norm_num) hC
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h4 hA) le_rfl)
          (le_mul_of_one_le_left hP (by linarith))
      _ = _ := by dsimp only [C, A, B, retainedDivergenceOperatorSourceNorm]; ring

/-- The value source after lifting a compressed component equation.
The only ambient term to restore on the left is the complement of the
constraint operator. -/
def retainedDivergenceProjectedValue {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (v p : Forms) : Forms :=
  let Qv := constraintOp S (fun _ => True) logM V 1 v
  fun μ x => piProj hG (p μ x) + (Qv μ x - piProj hG (Qv μ x))

private def divergenceProjectionL {G : GaugeGroup N} (hG : G.LieInput) : Mat →ₗ[ℂ] Mat where
  toFun := piProj hG
  map_add' := proj_add hG
  map_smul' := proj_smul hG

private theorem retained_divergence_projection_local_norm {G : GaugeGroup N} (hG : G.LieInput)
    {ι : Type} [Finite ι] (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) (f : ι → Scalars) :
    landauLocalHolderNorm V w β σ (fun i x => piProj hG (f i x)) ≤
      Real.sqrt N * landauLocalHolderNorm V w β σ f := by
  let c := Real.sqrt N
  let π := divergenceProjectionL hG
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hVal (b : Bond (SequenceAverages.N0 S)) : V.val b ∈ G.complexified := by
    rw [Config.val]
    split_ifs
    · exact hV _ _
    · exact G.complexified.inv_mem (hV _ _)
  have hHol (γ : List (Bond (SequenceAverages.N0 S))) : V.hol γ ∈ G.complexified := by
    unfold Config.hol
    apply G.complexified.list_prod_mem
    intro g hg
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
    exact hVal b
  choose A H hA hH hTotal hPoint hDiff using fun y => local_box_envelopes V w hw β σ f y
  refine retained_local_holder_norm_le V w (fun y => (hw y).le) β σ _
    (fun y => c * A y) (fun y => c * H y) _ (fun y => mul_nonneg hc (hA y))
    (fun y => mul_nonneg hc (hH y)) ?_ ?_ ?_
  · intro y i x hx
    exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left (hPoint y i x hx) hc)
  · intro y i x x' γ hx hx' hne hd hp
    change ‖Ad (V.hol γ) (piProj hG (f i x')) - piProj hG (f i x)‖ ≤ _
    rw [← proj_Ad hG (hHol γ)]
    change ‖π (Ad (V.hol γ) (f i x')) - π (f i x)‖ ≤ _
    rw [← map_sub]
    exact (opNorm_proj_le hG _).trans
      ((mul_le_mul_of_nonneg_left (hDiff y i x x' γ hx hx' hne hd hp) hc).trans_eq (by ring))
  · intro y
    let a := a0 S * aB S y
    have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
    change w y * a^(-σ) * (c * A y + c * H y) ≤ _
    calc
      _ = (a^(-σ) * c) * (w y * (A y + H y)) := by ring
      _ ≤ (a^(-σ) * c) * (a^σ * landauLocalHolderNorm V w β σ f) :=
        mul_le_mul_of_nonneg_left (hTotal y) (mul_nonneg (Real.rpow_nonneg ha.le _) hc)
      _ = c * (a^(-σ) * a^σ) * landauLocalHolderNorm V w β σ f := by ring
      _ = _ := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Lift the supported equation to the physical form of the solution
estimate, projecting the four backward sources through the covariant stencil. -/
theorem retained_divergence_lift_compressed_equation {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (v p : Forms) (J : Fin 4 → Forms)
    (hv : ∀ μ x, v μ x ∈ G.lieC) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    P (T v) = P (physicalVectorDivergence false (aC S) V J + p) →
    ∀ μ x, x ∈ bondsOf D μ →
      T v μ x = physicalVectorDivergence false (aC S) V (fun κ i y => piProj hG (J κ i y)) μ x +
        retainedDivergenceProjectedValue hG V v p μ x := by
  intro D P T hEq μ x hx
  let M := G.lieCSubmodule hG
  let R := RsD S hG (fun _ => True) logM V 1 D
  let z := R (Ds1L (aC S) V v)
  let b := D0L (aC S) V z μ x
  let H := hessOp (aC S) hG V v μ x
  let Q := constraintOp S (fun _ => True) logM V 1 v μ x
  let F := physicalVectorDivergence false (aC S) V J μ x
  have hP₀ : piF0 hG D z = z :=
    retainedFluctuation_RsD_supported hG ΩD V (Ds1L (aC S) V v)
  have hz (y : Fine) : z y ∈ M := by
    have he := congrFun hP₀ y
    change D.indicator (fun t => piProj hG (z t)) y = z y at he
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy] at he
      rw [← he]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hy] at he
      rw [← he]
      exact M.zero_mem
  have hb : b ∈ G.lieC :=
    M.smul_mem _ (M.sub_mem (GaugeGroup.Ad_mem_lieC hG (hV μ x) (hz _)) (hz _))
  have hH : H ∈ G.lieC := hessOp_mem (aC S) hG hV hv μ x
  let π := divergenceProjectionL hG
  have hF : piProj hG F = physicalVectorDivergence false (aC S) V (fun κ i y => π (J κ i y)) μ x := by
    unfold F
    simp only [physicalVectorDivergence_apply]
    change π (∑ κ, Dbw (aC S) V κ (J κ μ) x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Dbw, map_smul, map_sub]
    exact congrArg (fun t : Mat => (aC S)⁻¹ • (t - π (J κ μ x)))
      (proj_Ad hG (G.complexified.inv_mem (hV κ _)) _)
  have hValue := congrFun (congrFun hEq μ) x
  change (bondsOf D μ).indicator (fun t => piProj hG (T v μ t)) x =
    (bondsOf D μ).indicator (fun t => piProj hG ((physicalVectorDivergence false (aC S) V J + p) μ t)) x
    at hValue
  simp only [Set.indicator_of_mem hx, Pi.add_apply] at hValue
  change piProj hG (H + b + Q) = piProj hG (F + p μ x) at hValue
  simp only [proj_add, RelativeAverage.piProj_self hG hH, RelativeAverage.piProj_self hG hb,
    hF] at hValue
  change H + b + Q = _ + (piProj hG (p μ x) + (Q - piProj hG Q))
  rw [show H + b + Q = (H + b + piProj hG Q) + (Q - piProj hG Q) by abel, hValue]
  exact add_assoc _ _ _

/-- The ambient value adjustment costs at most the projection norm on
the original value source and its complement on the constraint term. -/
theorem retained_divergence_projected_value_bound {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (v p : Forms) :
    landauValueNorm w (-3) (retainedDivergenceProjectedValue hG V v p) ≤
      Real.sqrt N * landauValueNorm w (-3) p +
        (1 + Real.sqrt N) * landauValueNorm w (-3) (constraintOp S (fun _ => True) logM V 1 v) := by
  apply landauValueNorm_le
  intro μ x
  let Q := constraintOp S (fun _ => True) logM V 1 v
  let t := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have ht : 0 ≤ t :=
    mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hP := opNorm_proj_le hG (p μ x)
  have hQ := opNorm_proj_le hG (Q μ x)
  have hValue : ‖retainedDivergenceProjectedValue hG V v p μ x‖ ≤
      Real.sqrt N * ‖p μ x‖ + (1 + Real.sqrt N) * ‖Q μ x‖ := by
    change ‖piProj hG (p μ x) + (Q μ x - piProj hG (Q μ x))‖ ≤ _
    linarith only [hP, hQ, norm_add_le (piProj hG (p μ x)) (Q μ x - piProj hG (Q μ x)),
      norm_sub_le (Q μ x) (piProj hG (Q μ x))]
  exact (mul_le_mul_of_nonneg_left hValue ht).trans
    ((le_of_eq (by ring)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (landauValue_sample_le w (-3) p μ x) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (landauValue_sample_le w (-3) Q μ x) (by positivity))))

/-- Apply the solution Hölder estimate to a compressed equation whose
right-hand side has the physical divergence representation. -/
theorem retained_divergence_operator_holder_of_equation {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β EL qQ Bsol : ℝ}
    (hEL : 1 ≤ EL) (hqQ : 0 ≤ qQ) (hSol : 0 ≤ Bsol) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let Nf := landauFieldNorm V w
    let Ng := retainedDivergenceOperatorGradientNorm V w β
    let Ns := retainedDivergenceOperatorSourceNorm V w β
    (∀ f, landauValueNorm w (-3) (constraintOp S (fun _ => True) logM V 1 f) ≤
      qQ * landauValueNorm w (-1) f) →
    (∀ (v p : Forms) (J : Fin 4 → Forms), (∀ μ x, v μ x ∈ G.lieC) →
      (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
      (∀ μ x, x ∈ bondsOf D μ →
        T v μ x = physicalVectorDivergence false (aC S) V J μ x + p μ x) →
      Ng v ≤ Bsol * (landauValueNorm w (-1) v +
        landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)) +
        (∑ κ, landauLocalHolderNorm V w β (-2) (J κ)) + landauValueNorm w (-3) p)) →
    ∀ (v : Forms) (K : Tensors) (ψ : Scalars) (p : Forms),
      P v = v → P (T v) = P (landauDivergenceCurrent V K ψ p) →
      (∀ μ, landauLocalHolderNorm V w β (-2) (fun _ : Unit => retainedDivergenceTranslate V μ ψ) ≤
        20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)) →
      Ng v ≤ Bsol * (Real.sqrt N * (80 * (S.L : ℝ)^2 * EL + 1) * Ns K ψ p +
        (2 + (1 + Real.sqrt N) * qQ) * Nf v) := by
  intro D P T Nf Ng Ns hQ hSolve v K ψ p hv hEq hTrans
  obtain ⟨J, hSource, hJNorm⟩ :=
    retained_divergence_operator_backward_sources V w hw β EL hEL K ψ p hTrans
  have hv₂ (μ : Fin 4) (x : Fine) : v μ x ∈ G.lieC := by
    have h := congrFun (congrFun hv μ) x
    change (bondsOf D μ).indicator (fun z => piProj hG (v μ z)) x = v μ x at h
    by_cases hx : x ∈ bondsOf D μ
    · rw [Set.indicator_of_mem hx] at h
      rw [← h]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hx] at h
      rw [← h]
      exact (G.lieCSubmodule hG).zero_mem
  have hvD (μ : Fin 4) (x : Fine) (hx : x ∉ bondsOf D μ) : v μ x = 0 := by
    have h := congrFun (congrFun hv μ) x
    change (bondsOf D μ).indicator (fun z => piProj hG (v μ z)) x = v μ x at h
    rwa [Set.indicator_of_notMem hx, eq_comm] at h
  have hEq' : P (T v) = P (physicalVectorDivergence false (aC S) V J + p) := by
    rwa [hSource]
  let p' := retainedDivergenceProjectedValue hG V v p
  have hLift := retained_divergence_lift_compressed_equation hG ΩD V hV v p J hv₂ hEq'
  have hP' := retained_divergence_projected_value_bound hG V w hw v p
  let g := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
  let K₀ := landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2)
  let ψ₀ := landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)
  let p₀ := landauValueNorm w (-3) p
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hK₀ : 0 ≤ K₀ := solution_holder_local_norm_nonneg V w hw β (-2) _ y₀
  have hψ₀ : 0 ≤ ψ₀ := solution_holder_local_norm_nonneg V w hw β (-2) _ y₀
  have hp₀ : 0 ≤ p₀ := solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) p
  have hpNs : p₀ ≤ Ns K ψ p := by
    change p₀ ≤ K₀ + ψ₀ + p₀
    linarith
  have hq₀ : (1 : ℝ) + Real.sqrt N ≥ 0 := by positivity
  have hvNorm : landauValueNorm w (-1) v ≤ Nf v := le_max_left _ _
  have hgNorm : landauValueNorm w (-2) g ≤ Nf v := le_max_right _ _
  have hQ' := (hQ v).trans (mul_le_mul_of_nonneg_left hvNorm hqQ)
  have hP'' : landauValueNorm w (-3) p' ≤ Real.sqrt N * Ns K ψ p +
      (1 + Real.sqrt N) * (qQ * Nf v) :=
    hP'.trans (add_le_add (mul_le_mul_of_nonneg_left hpNs (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hQ' hq₀))
  let J' : Fin 4 → Forms := fun κ i x => piProj hG (J κ i x)
  have hJ' : (∑ κ, landauLocalHolderNorm V w β (-2) (J' κ)) ≤
      Real.sqrt N * (80 * (S.L : ℝ)^2 * EL * Ns K ψ p) := by
    calc
      _ ≤ ∑ κ, Real.sqrt N * landauLocalHolderNorm V w β (-2) (J κ) :=
        Finset.sum_le_sum fun κ _ => retained_divergence_projection_local_norm hG V hV w hw β (-2) (J κ)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hp₀).trans hJNorm) (Real.sqrt_nonneg _)
  have hh := hSolve v p' J' hv₂ hvD hLift
  refine hh.trans (mul_le_mul_of_nonneg_left
    ((add_le_add (add_le_add (add_le_add hvNorm hgNorm) hJ') hP'').trans_eq ?_) hSol)
  ring

/-- The scalar remainder followed by the scalar Green applied to the
divergence of a value source. This is the scalar part of Δ₂π. -/
theorem retained_divergence_projected_quadratic_scalar_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (w : Bp S → ℝ) {δ β EL Bg Bh Bph : ℝ}
    (hw : landauWeightOfRate (δ / 8) w) (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hBph : 0 ≤ Bph)
    (hGreen : RetainedGlobalGreenClaims hG ΩD V δ Bg)
    (hSrc : RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph)
    (g : Forms) (hg : ∀ i x, g i x ∈ G.lieC) :
    let D := S.ef ⁻¹' ΩD
    let G₀ := Gp S hG (fun _ => True) logM V 1 D
    let R := RsD S hG (fun _ => True) logM V 1 D
    landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (G₀ (Ds1L (aC S) V g))) ≤
      (4 * Bph + 16 * EL * Bg^2) * landauValueNorm w (-3) g := by
  classical
  intro D G₀ R
  let H := PsD S hG (fun _ => True) logM V 1 D
  let f := G₀ (Ds1L (aC S) V g)
  let M := landauValueNorm w (-3) g
  have hM : 0 ≤ M := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) (-3) g
  have hGw : RetainedWeightedValueBound w (-3) g M := by
    intro y i x hx
    obtain ⟨hScale, hBlock⟩ := SmallFieldDecay.sc_mem_blk S.toDomSeq y.2 hx
    have h := retained_solution_weighted_sample w (-3) g i x
    change w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ * ‖g i x‖ ≤
      vectorBlockSpacing S x ^ (-3 : ℝ) * M at h
    have hY : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y := Subtype.ext hBlock
    have hA : vectorBlockSpacing S x = a0 S * aB S y := by
      unfold vectorBlockSpacing aB
      rw [hScale]
    rwa [hY, hA] at h
  have hFw := hGreen.scalarDivergence w hw (-3) (by norm_num) g M hM hg hGw
  have hF : landauValueNorm w (-2) (fun _ : Unit => f) ≤ Bg * M := by
    apply retained_solution_norm_of_weighted
    simpa only [show (-3 : ℝ) + 1 = -2 by norm_num] using hFw
  have hfSupp : piF0 hG D f = f := (Gp_supp S hG V 1 D (fun _ => True) logM _).1
  have hfLie (x : Fine) : f x ∈ G.lieC := by
    have he := congrFun hfSupp x
    change D.indicator (fun z => piProj hG (f z)) x = f x at he
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx] at he
      rw [← he]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hx] at he
      rw [← he]
      exact (G.lieCSubmodule hG).zero_mem
  let row (κ : Fin 4) (_ : Unit) := G₀ (Dbw (aC S) V κ (g κ))
  have hRow (κ : Fin 4) : landauLocalHolderNorm V w β (-2) (row κ) ≤ Bph * M := by
    have hm : landauValueNorm w (-3) (fun _ : Unit => g κ) ≤ M :=
      landauValueNorm_le w (-3) _ (fun _ x => landauValue_sample_le w (-3) g κ x)
    exact ((hSrc.scalar (g κ) (hg κ)).2.2 κ).trans (mul_le_mul_of_nonneg_left hm hBph)
  have hSum : ∀ s : Finset (Fin 4),
      landauLocalHolderNorm V w β (-2) (∑ κ ∈ s, row κ) ≤
        ∑ κ ∈ s, landauLocalHolderNorm V w β (-2) (row κ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, retained_divergence_local_norm_zero V w hw.1 β (-2), le_rfl]
    | insert κ s hκ ih =>
      rw [Finset.sum_insert hκ, Finset.sum_insert hκ]
      exact (retained_divergence_local_norm_add_le V w hw.1 β (-2) _ _).trans
        (add_le_add_right ih _)
  have hRows : (fun _ : Unit => f) = ∑ κ, row κ := by
    funext i x
    simp only [f, row, Ds1L_apply, Finset.sum_apply]
    change G₀ (fun y => ∑ κ, Dbw (aC S) V κ (g κ) y) x = _
    have hsum : (fun y => ∑ κ, Dbw (aC S) V κ (g κ) y) =
        ∑ κ, Dbw (aC S) V κ (g κ) := by
      funext y
      simp only [Finset.sum_apply]
    rw [hsum, map_sum, Finset.sum_apply]
  have hf : landauLocalHolderNorm V w β (-2) (fun _ : Unit => f) ≤ 4 * Bph * M := by
    rw [hRows]
    exact (hSum Finset.univ).trans ((Finset.sum_le_sum fun κ _ => hRow κ).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring))
  have hP := (hSrc.scalar f hfLie).1.trans
    (mul_le_mul_of_nonneg_left hF (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hEL) hBg))
  have hR : R f = f - H f := by
    change piF0 hG D f - H f = f - H f
    rw [hfSupp]
  change landauLocalHolderNorm V w β (-2) (fun _ : Unit => R f) ≤ _
  rw [hR]
  have hDiff : (fun _ : Unit => f - H f) = (fun _ : Unit => f) - (fun _ : Unit => H f) := rfl
  rw [hDiff]
  refine (retained_divergence_local_norm_sub_le V w hw.1 β (-2) _ _).trans ?_
  have hELBg : 0 ≤ EL * Bg^2 * M := by positivity
  nlinarith only [hf, hP, hELBg]

private theorem retained_divergence_source_add (V : Cfg)
    (K K' : Tensors) (ψ ψ' : Scalars) (p p' : Forms) :
    landauDivergenceCurrent V (K + K') (ψ + ψ') (p + p') =
      landauDivergenceCurrent V K ψ p + landauDivergenceCurrent V K' ψ' p' := by
  funext μ x
  have hK : Ds2 (aC S) V (K + K') μ x = Ds2 (aC S) V K μ x + Ds2 (aC S) V K' μ x := by
    unfold Ds2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : ν = μ
    · subst ν
      simp
    · simp only [ite_eq_left h, Pi.add_apply, Dbw, Ad_add, smul_add, smul_sub]
      abel
  simp only [landauDivergenceCurrent, Pi.add_apply, hK, D0, Dfw, Ad_add, smul_add, smul_sub]
  abel

private theorem retained_divergence_source_norm_add_le (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (β : ℝ) (K K' : Tensors) (ψ ψ' : Scalars) (p p' : Forms) :
    retainedDivergenceOperatorSourceNorm V w β (K + K') (ψ + ψ') (p + p') ≤
      retainedDivergenceOperatorSourceNorm V w β K ψ p +
        retainedDivergenceOperatorSourceNorm V w β K' ψ' p' := by
  have hK := retained_divergence_local_norm_add_le V w hw β (-2)
    (fun i : Fin 4 × Fin 4 => K i.1 i.2) (fun i : Fin 4 × Fin 4 => K' i.1 i.2)
  have hψ := retained_divergence_local_norm_add_le V w hw β (-2)
    (fun _ : Unit => ψ) (fun _ : Unit => ψ')
  have hp : landauValueNorm w (-3) (p + p') ≤ landauValueNorm w (-3) p + landauValueNorm w (-3) p' := by
    apply landauValueNorm_le
    intro i x
    let t := landauSiteWeight w x * vectorBlockSpacing S x^(-(-3 : ℝ))
    have ht : 0 ≤ t := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    change t * ‖p i x + p' i x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
    rw [mul_add]
    exact add_le_add (landauValue_sample_le w (-3) p i x) (landauValue_sample_le w (-3) p' i x)
  unfold retainedDivergenceOperatorSourceNorm
  exact (add_le_add (add_le_add hK hψ) hp).trans_eq (by ring)

/-- The Hölder response of an actual corrected Green operator, once
its correction is written as a controlled divergence source. -/
theorem retained_divergence_corrected_green_holder {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β EL qQ Bsol B : ℝ}
    (hEL : 1 ≤ EL) (hqQ : 0 ≤ qQ) (hSol : 0 ≤ Bsol) (hB : 0 ≤ B)
    (C : Module.End ℂ Forms) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := cinv P (T - C)
    let Ns := retainedDivergenceOperatorSourceNorm V w β
    let Nf := landauFieldNorm V w
    let Ng := retainedDivergenceOperatorGradientNorm V w β
    let a := Real.sqrt N * (80 * (S.L : ℝ)^2 * EL + 1)
    let b := 2 + (1 + Real.sqrt N) * qQ
    IsUnit (ckern P (T - C)) →
    (∀ K ψ p, Nf (F (landauDivergenceCurrent V K ψ p)) ≤ B * Ns K ψ p) →
    (∀ f, landauValueNorm w (-3) (constraintOp S (fun _ => True) logM V 1 f) ≤
      qQ * landauValueNorm w (-1) f) →
    (∀ (v p : Forms) (J : Fin 4 → Forms), (∀ μ x, v μ x ∈ G.lieC) →
      (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
      (∀ μ x, x ∈ bondsOf D μ →
        T v μ x = physicalVectorDivergence false (aC S) V J μ x + p μ x) →
      Ng v ≤ Bsol * (landauValueNorm w (-1) v +
        landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)) +
        (∑ κ, landauLocalHolderNorm V w β (-2) (J κ)) + landauValueNorm w (-3) p)) →
    (∀ ψ μ, landauLocalHolderNorm V w β (-2) (fun _ : Unit => retainedDivergenceTranslate V μ ψ) ≤
      20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)) →
    (∀ v, P v = v → ∃ K' ψ' p',
      (∀ i j x, K' i j x ∈ G.lieC) ∧ (∀ x, ψ' x ∈ G.lieC) ∧
      C v = landauDivergenceCurrent V K' ψ' p' ∧ Ns K' ψ' p' ≤ 2 * Nf v) →
    ∀ K ψ p, Ng (F (landauDivergenceCurrent V K ψ p)) ≤
      Bsol * (a * (1 + 2 * B) + b * B) * Ns K ψ p := by
  intro D P T F Ns Nf Ng a b hUnit hF hQ hSolEq hTrans hCor K ψ p
  let f := landauDivergenceCurrent V K ψ p
  let v := F f
  obtain ⟨hv, heq⟩ := retained_divergence_corrected_green_equation hG ΩD V C f hUnit
  obtain ⟨K', ψ', p', _, _, hCv, hNorm⟩ := hCor v hv
  rw [hCv, ← retained_divergence_source_add] at heq
  have hTotal : Ns (K + K') (ψ + ψ') (p + p') ≤ (1 + 2 * B) * Ns K ψ p := by
    refine (retained_divergence_source_norm_add_le V w hw β K K' ψ ψ' p p').trans ?_
    exact (add_le_add le_rfl (hNorm.trans
      (mul_le_mul_of_nonneg_left (hF K ψ p) (by norm_num)))).trans_eq (by ring)
  have hh := retained_divergence_operator_holder_of_equation hG ΩD V hV w hw hEL hqQ hSol
    hQ hSolEq v (K + K') (ψ + ψ') (p + p') hv heq
    (hTrans (ψ + ψ'))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hTotal ha) (mul_le_mul_of_nonneg_left (hF K ψ p) hb)) hSol |>.trans_eq ?_)
  ring

/-- The gauge transpose in Δ₂π contributes a scalar gradient and a
value term. Its scalar field is bounded in the physical source norm. -/
theorem retained_divergence_projected_quadratic_source {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ μ x, V μ x ∈ G.complexified) (J v : Forms)
    (w : Bp S → ℝ) {δ β EL Bg Bh Bph : ℝ}
    (hw : landauWeightOfRate (δ / 8) w) (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hBph : 0 ≤ Bph)
    (hGreen : RetainedGlobalGreenClaims hG ΩD V δ Bg)
    (hSrc : RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let g := dirichletDelta2 hG ΩD V J (dirichletPcal hG d v)
    let χ := RsD S hG (fun _ => True) logM V 1 D
      (Gp S hG (fun _ => True) logM V 1 D (Ds1L (aC S) V g))
    (∀ x, χ x ∈ G.lieC) ∧
    dirichletDelta2pi hG ΩD V J v = landauDivergenceCurrent V 0 (-χ) g ∧
    retainedDivergenceOperatorSourceNorm V w β 0 (-χ) g ≤
      (1 + (4 * Bph + 16 * EL * Bg^2) * Real.sqrt N) * landauValueNorm w (-3) g := by
  intro D d g χ
  let P := piF0 hG D
  let F := Gp S hG (fun _ => True) logM V 1 D
  let R := RsD S hG (fun _ => True) logM V 1 D
  let h := piF1 hG Set.univ g
  have hD : P (piF0 hG Set.univ (Ds1L (aC S) V g)) = P (Ds1L (aC S) V g) := by
    funext x
    by_cases hx : x ∈ D
    · simp [P, piF0, hx, proj_idem]
    · simp [P, piF0, hx]
  have hF : F (Ds1L (aC S) V h) = F (Ds1L (aC S) V g) := by
    have hComm := Ds1L_scale_pi S hG V hV (aC S) g
    change piF0 hG Set.univ (Ds1L (aC S) V g) = Ds1L (aC S) V h at hComm
    have hAbsorb (q : Scalars) : F (P q) = F q := cinv_P (piF0_idem hG D) q
    calc
      _ = F (piF0 hG Set.univ (Ds1L (aC S) V g)) := congrArg F hComm.symm
      _ = F (P (piF0 hG Set.univ (Ds1L (aC S) V g))) := (hAbsorb _).symm
      _ = F (P (Ds1L (aC S) V g)) := congrArg F hD
      _ = _ := hAbsorb _
  have hLie (i : Fin 4) (x : Fine) : h i x ∈ G.lieC := by
    change piF1 hG Set.univ g i x ∈ _
    rw [piF1_univ_apply]
    exact proj_mem hG _
  have hNorm : landauValueNorm w (-3) h ≤ Real.sqrt N * landauValueNorm w (-3) g := by
    apply landauValueNorm_le
    intro i x
    change retainedAverageFineWeight S w (-3) x * ‖piF1 hG Set.univ g i x‖ ≤ _
    rw [piF1_univ_apply]
    have ht : 0 ≤ retainedAverageFineWeight S w (-3) x :=
      mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    refine (mul_le_mul_of_nonneg_left (opNorm_proj_le hG (g i x)) ht).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (landauValue_sample_le w (-3) g i x) (Real.sqrt_nonneg _)
  have hChiNorm : landauLocalHolderNorm V w β (-2) (fun _ : Unit => χ) ≤
      (4 * Bph + 16 * EL * Bg^2) * (Real.sqrt N * landauValueNorm w (-3) g) := by
    change landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (F (Ds1L (aC S) V g))) ≤ _
    rw [← hF]
    exact (retained_divergence_projected_quadratic_scalar_bound hG ΩD V w hw hEL hBg hBph
      hGreen hSrc h hLie).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
  have hChiSupp : piF0 hG D χ = χ :=
    retainedFluctuation_RsD_supported hG ΩD V (F (Ds1L (aC S) V g))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := congrFun hChiSupp x
    change D.indicator (fun y => piProj hG (χ y)) x = χ x at hx
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h] at hx
      rw [← hx]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem h] at hx
      rw [← hx]
      exact (G.lieCSubmodule hG).zero_mem
  · change g - D0L (aC S) V χ = landauDivergenceCurrent V (0 : Tensors) (-χ) g
    have hZ : Ds2 (aC S) V (0 : Tensors) = 0 := by
      funext i z
      simp [Ds2, Dbw, Ad]
    change g - D0L (aC S) V χ = Ds2 (aC S) V (0 : Tensors) +
      D0L (aC S) V (-χ) + g
    rw [hZ, zero_add, map_neg]
    abel
  · unfold retainedDivergenceOperatorSourceNorm
    change landauLocalHolderNorm V w β (-2) (0 : Fin 4 × Fin 4 → Scalars) +
      landauLocalHolderNorm V w β (-2) (-(fun _ : Unit => χ)) +
        landauValueNorm w (-3) g ≤ _
    rw [retained_divergence_local_norm_zero V w hw.1 β (-2), zero_add,
      retained_divergence_local_norm_neg V w hw.1 β (-2)]
    exact (add_le_add_left hChiNorm _).trans_eq (by ring)

private theorem retained_divergence_supported_scalar_lie {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (f : Scalars) (hf : piF0 hG D f = f) (x : Fine) : f x ∈ G.lieC := by
  have hx := congrFun hf x
  change D.indicator (fun z => piProj hG (f z)) x = f x at hx
  by_cases h : x ∈ D
  · rw [Set.indicator_of_mem h] at hx
    rw [← hx]
    exact proj_mem hG _
  · rw [Set.indicator_of_notMem h] at hx
    rw [← hx]
    exact (G.lieCSubmodule hG).zero_mem

/-- The actual three fields of the first correction, with their
divergence identity and Lie-valued differential sources. -/
theorem retained_divergence_first_correction_source {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (K : Tensors) (ψ : Scalars) (p v : Forms)
    (hAnti : ∀ i j x, K j i x = -K i j x)
    (hK : ∀ i j x, K i j x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) :
    let D := S.ef ⁻¹' ΩD
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let lam := dirichletGaugeFunction S hG d v
    let K' : Tensors := fun i j x => Complex.I • brk (K i j x) (lam x)
    let ψ' := landauDivergencePsi hG d K ψ p v
    let p' := (1 / 2 : ℂ) • mTilde (aC S) V K ψ p J lam
    UnitG' S hG d → UnitMD S hG d →
    (∀ f : Scalars, piF0 hG D f = f →
      piB S hG D (Qpseq S d.inN d.log V f) = Qpseq S d.inN d.log V f) →
    (∀ i j x, K' i j x ∈ G.lieC) ∧ (∀ x, ψ' x ∈ G.lieC) ∧
      dirichletDeltaPi S hG d v = landauDivergenceCurrent V K' ψ' p' := by
  intro D J d lam K' ψ' p' hG₀ hM₀ hQ
  have hLam (x : Fine) : lam x ∈ G.lieC :=
    retained_divergence_supported_scalar_lie hG D lam (dirichletGaugeFunction_supported hG d v) x
  have hK' (i j : Fin 4) (x : Fine) : K' i j x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.commutator_mem_lieC hG (hK i j x) (hLam x))
  let M := G.lieCSubmodule hG
  let b : Scalars := fun x => brk (ψ x) (lam x)
  let G₀ := Gp S hG d.inN d.log V 1 D
  let R := RsD S hG d.inN d.log V 1 D
  let P := PsD S hG d.inN d.log V 1 D
  let k := k0V (aC S) V v lam K ψ p + Ds1L (aC S) V (kV (aC S) V v lam K ψ p)
  have hb (x : Fine) : b x ∈ M := GaugeGroup.commutator_mem_lieC hG (hψ x) (hLam x)
  have hP : piF0 hG D (P b) = P b := by
    change piF0 hG D (Xop (piB S hG D) G₀ (Qpseq S d.inN d.log V)
      (QpseqStar S d.inN d.log V) b) = _
    rw [Xop_apply]
    exact (Gp_supp S hG V 1 D d.inN d.log _).1
  have hR : piF0 hG D (R (G₀ k)) = R (G₀ k) :=
    retainedFluctuation_RsD_supported hG ΩD V (G₀ k)
  have hψ' (x : Fine) : ψ' x ∈ G.lieC := by
    change (Complex.I / 2) • b x + (Complex.I / 2) • P b x + (1 / 2 : ℂ) • R (G₀ k) x ∈ M
    exact M.add_mem
      (M.add_mem (M.smul_mem _ (hb x))
        (M.smul_mem _ (retained_divergence_supported_scalar_lie hG D (P b) hP x)))
      (M.smul_mem _ (retained_divergence_supported_scalar_lie hG D (R (G₀ k)) hR x))
  exact ⟨hK', hψ', dirichletDeltaPi_divergence_vertex hG d hG₀ hM₀ hQ K hAnti ψ hψ p rfl v⟩

/-- A physical divergence representation with a specified source bound. -/
def RetainedDivergenceCorrectionRepresentation (G : GaugeGroup N) (V : Cfg)
    (w : Bp S → ℝ) (β : ℝ) (f : Forms) (M : ℝ) : Prop :=
  ∃ (K : Tensors) (ψ : Scalars) (p : Forms),
    (∀ i j x, K i j x ∈ G.lieC) ∧ (∀ x, ψ x ∈ G.lieC) ∧
    f = landauDivergenceCurrent V K ψ p ∧ retainedDivergenceOperatorSourceNorm V w β K ψ p ≤ M

private theorem retained_divergence_correction_add {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ)
    (f g : Forms) {M M' : ℝ}
    (hf : RetainedDivergenceCorrectionRepresentation G V w β f M)
    (hg : RetainedDivergenceCorrectionRepresentation G V w β g M') :
    RetainedDivergenceCorrectionRepresentation G V w β (f + g) (M + M') := by
  obtain ⟨K, ψ, p, hK, hψ, rfl, hf⟩ := hf
  obtain ⟨K', ψ', p', hK', hψ', rfl, hg⟩ := hg
  exact ⟨K + K', ψ + ψ', p + p',
    fun i j x => (G.lieCSubmodule hG).add_mem (hK i j x) (hK' i j x),
    fun x => (G.lieCSubmodule hG).add_mem (hψ x) (hψ' x),
    (retained_divergence_source_add V K K' ψ ψ' p p').symm,
    (retained_divergence_source_norm_add_le V w hw β K K' ψ ψ' p p').trans (add_le_add hf hg)⟩

private theorem retained_divergence_correction_value {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ) (f : Forms) :
    RetainedDivergenceCorrectionRepresentation G V w β f (landauValueNorm w (-3) f) := by
  refine ⟨0, 0, f, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
    fun _ => (G.lieCSubmodule hG).zero_mem, ?_, ?_⟩
  · funext i x
    simp [landauDivergenceCurrent, Ds2, Dbw, D0, Dfw, Ad]
  · unfold retainedDivergenceOperatorSourceNorm
    change landauLocalHolderNorm V w β (-2) (0 : Fin 4 × Fin 4 → Scalars) +
      landauLocalHolderNorm V w β (-2) (0 : Unit → Scalars) + landauValueNorm w (-3) f ≤ _
    rw [retained_divergence_local_norm_zero V w hw β (-2),
      retained_divergence_local_norm_zero V w hw β (-2), add_zero, zero_add]

/-- The four Green equations use only the two first-order and
projected quadratic representations and the unprojected value bound. -/
theorem retained_divergence_operator_corrections {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J v : Forms) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β M : ℝ) (hM : 0 ≤ M) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let L := dirichletDeltaPi S hG d
    let Q := dirichletDelta2 hG ΩD V J
    let Qπ := dirichletDelta2pi hG ΩD V J
    RetainedDivergenceCorrectionRepresentation G V w β (L v) M →
    RetainedDivergenceCorrectionRepresentation G V w β (Qπ v) M →
    landauValueNorm w (-3) (Q v) ≤ M →
    ∀ C ∈ [0, L, L + Qπ, Q],
      RetainedDivergenceCorrectionRepresentation G V w β (C v) (2 * M) := by
  intro d L Q Qπ hL hQπ hQ C hC
  have enlarge (f : Forms) {m : ℝ} (h : m ≤ 2 * M)
      (hf : RetainedDivergenceCorrectionRepresentation G V w β f m) :
      RetainedDivergenceCorrectionRepresentation G V w β f (2 * M) := by
    obtain ⟨K, ψ, p, hK, hψ, heq, hn⟩ := hf
    exact ⟨K, ψ, p, hK, hψ, heq, hn.trans h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · rw [LinearMap.zero_apply]
    apply enlarge (0 : Forms) (m := landauValueNorm w (-3) (0 : Forms)) _
      (retained_divergence_correction_value hG V w hw β 0)
    rw [retained_divergence_value_norm_zero w hw (-3)]
    positivity
  · exact enlarge _ (by linarith) hL
  · rw [LinearMap.add_apply, two_mul]
    change RetainedDivergenceCorrectionRepresentation G V w β (L v + Qπ v) (M + M)
    exact retained_divergence_correction_add hG V w hw β _ _ hL hQπ
  · exact enlarge _ (hQ.trans (by linarith)) (retained_divergence_correction_value hG V w hw β _)

private theorem retained_divergence_local_norm_sum_le {ι κ : Type} [Finite ι]
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ)
    (f : κ → ι → Fine → Mat) (s : Finset κ) :
    landauLocalHolderNorm V w β σ (∑ k ∈ s, f k) ≤
      ∑ k ∈ s, landauLocalHolderNorm V w β σ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, retained_divergence_local_norm_zero V w hw β σ, le_rfl]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (retained_divergence_local_norm_add_le V w hw β σ _ _).trans
      (add_le_add_right ih _)

/-- A positive-scale enlarged determining block is in the wide
Dirichlet domain. -/
theorem retained_divergence_positive_tile_in_domain (ΩD : Set Torus) (hWide : S.IsWide ΩD)
    (hRM : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ))
    (y : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (x : Fine)
    (hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1) : x ∈ S.ef ⁻¹' ΩD := by
  let j := S.toDomSeq.sc y.1
  have hJ : j ≤ S.k := S.toDomSeq.sc_le y.1
  have hY : S.ef y.1 ∈ S.Ω j := S.ef_mem_sc y.1
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) :=
    (by nlinarith : 2 * (S.L : ℝ) ≤ 4 * (S.L : ℝ)^2).trans hRM
  have hD : dist (S.ef x) (S.ef y.1) < sp S.L S.k j := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have hh : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ)^j := by exact_mod_cast hx
    simpa only [sp, mul_comm (eta S.L S.k)] using
      mul_lt_mul_of_pos_right hh (eta_pos (k := S.k) S.Lpos)
  change S.ef x ∈ ΩD
  rcases hWide with h | h
  · rw [h]
    trivial
  · by_cases hj : j = 1
    · rw [hj] at hY hD
      have hs := Lattices.sp_pos (k := S.k) S.Lpos 1
      exact h _ ⟨_, hY, hD.le.trans (by linarith)⟩
    · have hs := Lattices.sp_pos (k := S.k) S.Lpos j
      have hz := S.layer_bonds_i hRM' hJ hY (hD.trans (by linarith : sp S.L S.k j < 2 * sp S.L S.k j))
      exact h _ ⟨_, S.Ω_anti (by omega : 1 ≤ j - 1) hz,
        by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩

/-- The scalar Dirichlet projection does not increase the local Hölder
norm of a Lie-valued scalar field. -/
theorem retained_divergence_scalar_compression_norm {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (hWide : S.IsWide ΩD)
    (hRM : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ))
    (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ)
    (f : Scalars) (hf : ∀ x, f x ∈ G.lieC) :
    landauLocalHolderNorm V w β σ (fun _ : Unit => piF0 hG (S.ef ⁻¹' ΩD) f) ≤
      landauLocalHolderNorm V w β σ (fun _ : Unit => f) := by
  let D := S.ef ⁻¹' ΩD
  choose A H hA hH hTot hVal hDiff using fun y =>
    local_box_envelopes V w hw β σ (fun _ : Unit => f) y
  have hFixed (x : Fine) (hx : x ∈ D) : piF0 hG D f x = f x := by
    change D.indicator (fun x => piProj hG (f x)) x = f x
    rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hf x)]
  refine retained_local_holder_norm_le V w (fun y => (hw y).le) β σ
    (fun _ : Unit => piF0 hG D f) A H _ hA hH ?_ ?_ ?_
  · intro y _ x hx
    change ‖piF0 hG D f x‖ ≤ _
    by_cases h : x ∈ D
    · rw [hFixed x h]
      exact hVal y () x hx
    · change ‖D.indicator (fun x => piProj hG (f x)) x‖ ≤ _
      rw [Set.indicator_of_notMem h, norm_zero]
      exact hA y
  · intro y _ x x' γ hx hx' hne hd hp
    have hy : 1 ≤ S.toDomSeq.sc y.1 := by
      by_contra! h
      have hy₀ : S.toDomSeq.sc y.1 = 0 := by omega
      rw [hy₀, pow_zero] at hx hx'
      exact hne ((eq_of_dinf_zero S (by omega : Blocks.dinf x y.1 = 0)).trans
        (eq_of_dinf_zero S (by omega : Blocks.dinf x' y.1 = 0)).symm)
    change ‖Ad (V.hol γ) (piF0 hG D f x') - piF0 hG D f x‖ ≤ _
    rw [hFixed x (retained_divergence_positive_tile_in_domain ΩD hWide hRM y hy x hx),
      hFixed x' (retained_divergence_positive_tile_in_domain ΩD hWide hRM y hy x' hx')]
    exact hDiff y () x x' γ hx hx' hne hd hp
  · intro y
    let a := a0 S * aB S y
    have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
    calc
      _ = a^(-σ) * (w y * (A y + H y)) := by ring
      _ ≤ a^(-σ) * (a^σ * landauLocalHolderNorm V w β σ (fun _ : Unit => f)) :=
        mul_le_mul_of_nonneg_left (hTot y) (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The weighted Hölder estimate for the scalar gauge remainder of
the divergence, with the coefficient of clause (v). -/
theorem retained_divergence_RDs_holder {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (hWide : S.IsWide ΩD) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β EL Bg Bh Bph : ℝ}
    (hRM : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)) (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg)
    (hSrc : RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph)
    (hBack : ∀ μ ψ, landauLocalHolderNorm V w β (-2)
      (fun _ : Unit => retainedDivergenceOrientedTranslate V μ false ψ) ≤
      20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ))
    (v : Forms) (hv : ∀ i x, v i x ∈ G.lieC) :
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (Ds1L (aC S) V v)) ≤
      (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL * retainedDivergenceOperatorGradientNorm V w β v := by
  intro R
  let D := S.ef ⁻¹' ΩD
  let P := PsD S hG (fun _ => True) logM V 1 D
  let f := Ds1L (aC S) V v
  let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
  let M := retainedDivergenceOperatorGradientNorm V w β v
  let row (μ : Fin 4) (_ : Unit) := Dbw (aC S) V μ (v μ)
  have hDiag (μ : Fin 4) : landauLocalHolderNorm V w β (-2) (fun _ : Unit => grad (μ, μ)) ≤ M := by
    have hh := retained_divergence_local_norm_of_selection V w hw β (-2)
      (fun _ : Unit => grad (μ, μ)) grad (0 : Unit → Scalars)
      (fun _ => Or.inl ⟨(μ, μ), rfl⟩)
    rw [retained_divergence_local_norm_zero V w hw β (-2), add_zero] at hh
    exact hh
  have hRow (μ : Fin 4) : landauLocalHolderNorm V w β (-2) (row μ) ≤
      20 * (S.L : ℝ)^2 * EL * M := by
    have hEq : Dbw (aC S) V μ (v μ) = retainedDivergenceOrientedTranslate V μ false (grad (μ, μ)) := by
      funext x
      rw [Dbw_eq_neg_Ad_Dfw]
      simp only [retainedDivergenceOrientedTranslate, grad, Bool.false_eq_true, ite_false, sub_eq_add_neg]
    change landauLocalHolderNorm V w β (-2) (fun _ : Unit => Dbw (aC S) V μ (v μ)) ≤ _
    rw [hEq]
    exact (hBack μ _).trans (mul_le_mul_of_nonneg_left (hDiag μ) (by positivity))
  have hRows : (fun _ : Unit => f) = ∑ μ, row μ := by
    funext i x
    simp only [f, row, Ds1L_apply, Finset.sum_apply]
    rfl
  have hf : landauLocalHolderNorm V w β (-2) (fun _ : Unit => f) ≤ 80 * (S.L : ℝ)^2 * EL * M := by
    rw [hRows]
    exact (retained_divergence_local_norm_sum_le V w hw β (-2) row Finset.univ).trans
      ((Finset.sum_le_sum fun μ _ => hRow μ).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring))
  have hfLie (x : Fine) : f x ∈ G.lieC := by
    let M₀ := G.lieCSubmodule hG
    change (∑ i, Dbw (aC S) V i (v i) x) ∈ M₀
    exact M₀.sum_mem fun i _ => M₀.smul_mem _ (M₀.sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV i _)) (hv i _)) (hv i x))
  have hVal : landauValueNorm w (-2) (fun _ : Unit => f) ≤
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => f) :=
    retained_solution_norm_of_weighted w (-2) _
      (retained_landau_value_bound_of_local V w hw β (-2) _ le_rfl)
  have hP := (hSrc.scalar f hfLie).1.trans (mul_le_mul_of_nonneg_left (hVal.trans hf)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hEL) hBg))
  have hC := (retained_divergence_scalar_compression_norm hG ΩD hWide hRM V w hw β (-2) f hfLie).trans hf
  change landauLocalHolderNorm V w β (-2) (fun _ : Unit => piF0 hG D f - P f) ≤ _
  have he : (fun _ : Unit => piF0 hG D f - P f) =
      (fun _ : Unit => piF0 hG D f) - (fun _ : Unit => P f) := rfl
  rw [he]
  exact (retained_divergence_local_norm_sub_le V w hw β (-2) _ _).trans
    ((add_le_add hC hP).trans_eq (by ring))

/-- The tensor field of the vertex is linear in the test form. -/
def retainedDivergenceVertexTensorL {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : Tensors) : Forms →ₗ[ℂ] Tensors where
  toFun v i j x := Complex.I • brk (K i j x) (dirichletGaugeFunction S hG d v x)
  map_add' v v' := by
    funext i j x
    simp only [map_add, Pi.add_apply, brk_add_right, smul_add]
  map_smul' c v := by
    funext i j x
    simp only [map_smul, Pi.smul_apply, brk_smul_right, RingHom.id_apply]
    exact smul_comm _ _ _

private def retainedDivergenceMtildeL (V : Cfg) (K : Tensors) (ψ : Scalars) (p J : Forms) :
    Scalars →ₗ[ℂ] Forms where
  toFun := mTilde (aC S) V K ψ p J
  map_add' l l' := by
    funext μ x
    let F (u : Scalars) (ν : Fin 4) := if ν ≠ μ then
      brk (K ν μ x) (Dbw (aC S) V ν u x) +
        (aC S) • brk (Dbw (aC S) V ν (K ν μ) x) (Dbw (aC S) V ν u x) else 0
    have hDb (ν : Fin 4) : Dbw (aC S) V ν (l + l') x =
        Dbw (aC S) V ν l x + Dbw (aC S) V ν l' x := Dbw_add' (aC S) V ν l l' x
    have hDf : Dfw (aC S) V μ (l + l') x =
        Dfw (aC S) V μ l x + Dfw (aC S) V μ l' x := Dfw_add'' (aC S) V μ l l' x
    have hSum : (∑ ν, F (l + l') ν) = (∑ ν, F l ν) + ∑ ν, F l' ν := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases h : ν = μ
      · simp only [F, ite_eq_right (not_not_intro h), add_zero]
      · simp only [F, ite_eq_left h, hDb, brk_add_right, smul_add]
        abel
    change mTilde (aC S) V K ψ p J (l + l') μ x =
      mTilde (aC S) V K ψ p J l μ x + mTilde (aC S) V K ψ p J l' μ x
    unfold mTilde
    change (2 * Complex.I) • brk (p μ x) ((l + l') x) -
      (2 * Complex.I) • (∑ ν, F (l + l') ν) - _ - _ = _
    rw [hSum]
    simp only [F, Pi.add_apply, hDf, brk_add_right, brk_add_left, smul_add, smul_sub]
    abel
  map_smul' c l := by
    funext μ x
    let F (u : Scalars) (ν : Fin 4) := if ν ≠ μ then
      brk (K ν μ x) (Dbw (aC S) V ν u x) +
        (aC S) • brk (Dbw (aC S) V ν (K ν μ) x) (Dbw (aC S) V ν u x) else 0
    have hDb (ν : Fin 4) : Dbw (aC S) V ν (c • l) x =
        c • Dbw (aC S) V ν l x := Dbw_smul' (aC S) V ν c l x
    have hDf : Dfw (aC S) V μ (c • l) x = c • Dfw (aC S) V μ l x :=
      Dfw_smul' (aC S) V μ c l x
    have hSum : (∑ ν, F (c • l) ν) = c • ∑ ν, F l ν := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases h : ν = μ
      · simp only [F, ite_eq_right (not_not_intro h), smul_zero]
      · simp only [F, ite_eq_left h, hDb, brk_smul_right, smul_add]
        rw [smul_comm (aC S) c]
    change mTilde (aC S) V K ψ p J (c • l) μ x = c • mTilde (aC S) V K ψ p J l μ x
    unfold mTilde
    change (2 * Complex.I) • brk (p μ x) ((c • l) x) -
      (2 * Complex.I) • (∑ ν, F (c • l) ν) - _ - _ = _
    rw [hSum]
    simp only [F, Pi.smul_apply, hDf, brk_smul_right, brk_smul_left, smul_smul, smul_add, smul_sub]
    module

/-- The value field of the vertex is linear in the supported gauge
function, with the physical factor one half. -/
def retainedDivergenceVertexValueL {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : Tensors) (ψ : Scalars) (p : Forms) : Forms →ₗ[ℂ] Forms :=
  (1 / 2 : ℂ) • (retainedDivergenceMtildeL d.U K ψ p d.J ∘ₗ dirichletGaugeFunction S hG d)

private def divergenceVertexFwL (V : Cfg) (i : Fin 4) : Module.End ℂ Scalars :=
  LinearMap.proj i ∘ₗ D0L (aC S) V

private def divergenceVertexBwL (V : Cfg) (i : Fin 4) : Module.End ℂ Scalars where
  toFun := Dbw (aC S) V i
  map_add' f g := funext fun x => Dbw_add' (aC S) V i f g x
  map_smul' c f := funext fun x => Dbw_smul' (aC S) V i c f x

private def divergenceVertexBrkL (f : Scalars) (left : Bool) : Module.End ℂ Scalars where
  toFun g x := if left then brk (f x) (g x) else brk (g x) (f x)
  map_add' g h := by
    funext x
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, Pi.add_apply,
      brk_add_left, brk_add_right]
  map_smul' c g := by
    funext x
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, Pi.smul_apply,
      RingHom.id_apply, brk_smul_left, brk_smul_right]

private def divergenceVertexTransportL (V : Cfg) (i : Fin 4) (positive : Bool) : Module.End ℂ Scalars where
  toFun f x := Ad (V.val ⟨x, i, positive⟩) (f ((⟨x, i, positive⟩ : Bond (SequenceAverages.N0 S)).plus))
  map_add' f g := by funext x; simp only [Pi.add_apply, Ad_add]
  map_smul' c f := by funext x; simp only [Pi.smul_apply, RingHom.id_apply, Ad_smul]

private def divergenceVertexCurvatureL (V : Cfg) (i j : Fin 4) : Module.End ℂ Scalars where
  toFun := kappaT (aC S) V i j
  map_add' f g := by
    funext x
    simp only [kappaT, Pi.add_apply, Ad_add, add_sub_add_comm, smul_add]
  map_smul' c f := by
    funext x
    simp only [kappaT, Pi.smul_apply, RingHom.id_apply, Ad_smul, ← smul_sub, smul_comm c]

private def divergenceVertexXL (V : Cfg) (L : Forms →ₗ[ℂ] Scalars) (μ : Fin 4) :
    Forms →ₗ[ℂ] Scalars :=
  (2 * Complex.I) • LinearMap.proj μ - Complex.I • (divergenceVertexFwL V μ ∘ₗ L)

private def divergenceVertexYL (L : Forms →ₗ[ℂ] Scalars) (μ : Fin 4) :
    Forms →ₗ[ℂ] Scalars :=
  (Complex.I * aC S) • LinearMap.proj μ + Complex.I • L

private def divergenceVertexK₀L (V : Cfg) (L : Forms →ₗ[ℂ] Scalars)
    (K : Tensors) (ψ : Scalars) (p : Forms) : Forms →ₗ[ℂ] Scalars := by
  classical
  exact
    (∑ μ, ∑ ν, if μ ≠ ν then
      divergenceVertexBrkL (K μ ν) false ∘ₗ
        ((2 * Complex.I) • (divergenceVertexFwL V μ ∘ₗ LinearMap.proj ν)) +
      (1 / 2 : ℂ) • (divergenceVertexBrkL (K μ ν) false ∘ₗ
        ((-Complex.I) • ((divergenceVertexFwL V μ ∘ₗ divergenceVertexFwL V ν -
          divergenceVertexFwL V ν ∘ₗ divergenceVertexFwL V μ) ∘ₗ L))) +
      (1 / 2 : ℂ) • (divergenceVertexCurvatureL V μ ν ∘ₗ
        divergenceVertexBrkL (K μ ν) false ∘ₗ (Complex.I • L)) else 0) +
    (∑ μ, divergenceVertexBrkL ψ false ∘ₗ divergenceVertexBwL V μ ∘ₗ divergenceVertexXL V L μ) +
    ∑ μ, divergenceVertexBrkL (p μ) false ∘ₗ divergenceVertexXL V L μ

private def divergenceVertexKL (V : Cfg) (L : Forms →ₗ[ℂ] Scalars)
    (K : Tensors) (ψ : Scalars) (p : Forms) (κ : Fin 4) : Forms →ₗ[ℂ] Scalars := by
  classical
  exact
    (∑ ν, if κ ≠ ν then
      divergenceVertexBrkL (K κ ν) false ∘ₗ divergenceVertexXL V L ν +
      divergenceVertexBrkL (K κ ν) false ∘ₗ
        ((aC S) • (divergenceVertexFwL V κ ∘ₗ divergenceVertexXL V L ν)) else 0) +
    (∑ μ, if μ ≠ κ then
      let A := divergenceVertexBrkL (K μ κ) false ∘ₗ (Complex.I • LinearMap.proj κ)
      let B := divergenceVertexBrkL (K μ κ) false ∘ₗ divergenceVertexFwL V μ ∘ₗ divergenceVertexYL L κ
      B + (divergenceVertexTransportL V μ false ∘ₗ A - A) +
        (divergenceVertexTransportL V μ false ∘ₗ B - B) else 0) +
    (-(divergenceVertexTransportL V κ true ∘ₗ divergenceVertexBrkL ψ false ∘ₗ
        divergenceVertexXL V L κ) +
      -(divergenceVertexTransportL V κ true ∘ₗ divergenceVertexBrkL ψ false ∘ₗ
        ((aC S) • (divergenceVertexBwL V κ ∘ₗ divergenceVertexXL V L κ))) +
      (divergenceVertexTransportL V κ true ∘ₗ divergenceVertexBrkL ψ false ∘ₗ
        (Complex.I • LinearMap.proj κ) - divergenceVertexBrkL ψ false ∘ₗ
        (Complex.I • LinearMap.proj κ)) +
      divergenceVertexBrkL ψ false ∘ₗ divergenceVertexBwL V κ ∘ₗ divergenceVertexYL L κ +
      (divergenceVertexTransportL V κ true ∘ₗ divergenceVertexBrkL ψ false ∘ₗ
        divergenceVertexBwL V κ ∘ₗ divergenceVertexYL L κ -
        divergenceVertexBrkL ψ false ∘ₗ divergenceVertexBwL V κ ∘ₗ divergenceVertexYL L κ)) +
    divergenceVertexBrkL (p κ) false ∘ₗ divergenceVertexYL L κ

/-- The scalar field of the vertex as a linear map of the test form. -/
def retainedDivergenceVertexScalarL {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : Tensors) (ψ : Scalars) (p : Forms) : Forms →ₗ[ℂ] Scalars :=
  let L := dirichletGaugeFunction S hG d
  let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
  let b := divergenceVertexBrkL ψ true ∘ₗ L
  let k := divergenceVertexK₀L d.U L K ψ p +
    Ds1L (aC S) d.U ∘ₗ LinearMap.pi (divergenceVertexKL d.U L K ψ p)
  (Complex.I / 2) • b + (Complex.I / 2) • (P ∘ₗ b) + (1 / 2 : ℂ) • (R ∘ₗ F ∘ₗ k)

private theorem divergenceVertexFwL_apply (V : Cfg) (i : Fin 4) (f : Scalars) (x : Fine) :
    divergenceVertexFwL V i f x = Dfw (aC S) V i f x := rfl

private theorem divergenceVertexBwL_apply (V : Cfg) (i : Fin 4) (f : Scalars) (x : Fine) :
    divergenceVertexBwL V i f x = Dbw (aC S) V i f x := rfl

private theorem divergenceVertexBrkL_left (f g : Scalars) (x : Fine) :
    divergenceVertexBrkL f true g x = brk (f x) (g x) := rfl

private theorem divergenceVertexBrkL_right (f g : Scalars) (x : Fine) :
    divergenceVertexBrkL f false g x = brk (g x) (f x) := rfl

private theorem divergenceVertexTransportL_true (V : Cfg) (i : Fin 4) (f : Scalars) (x : Fine) :
    divergenceVertexTransportL V i true f x = Ad (V i x) (f (x + unit _ i)) := rfl

private theorem divergenceVertexTransportL_false (V : Cfg) (i : Fin 4) (f : Scalars) (x : Fine) :
    divergenceVertexTransportL V i false f x = Ad (V i (x - unit _ i))⁻¹ (f (x - unit _ i)) := rfl

private theorem divergenceVertexCurvatureL_apply (V : Cfg) (i j : Fin 4) (f : Scalars) (x : Fine) :
    divergenceVertexCurvatureL V i j f x = kappaT (aC S) V i j f x := rfl

private theorem divergenceVertexXL_apply (V : Cfg) (L : Forms →ₗ[ℂ] Scalars) (i : Fin 4)
    (v : Forms) : divergenceVertexXL V L i v = Xv (aC S) V v (L v) i := rfl

private theorem divergenceVertexYL_apply (L : Forms →ₗ[ℂ] Scalars) (i : Fin 4)
    (v : Forms) : divergenceVertexYL L i v = Yv (aC S) v (L v) i := rfl

private theorem divergenceVertex_ite_apply (p : Prop) [Decidable p] (A B : Forms →ₗ[ℂ] Scalars)
    (v : Forms) (x : Fine) : (if p then A else B) v x = if p then A v x else B v x := by
  split_ifs <;> rfl

private theorem divergenceVertexK₀L_apply (V : Cfg) (L : Forms →ₗ[ℂ] Scalars)
    (K : Tensors) (ψ : Scalars) (p v : Forms) :
    divergenceVertexK₀L V L K ψ p v = k0V (aC S) V v (L v) K ψ p := by
  funext x
  simp only [divergenceVertexK₀L, k0V, k0K, k0psi, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finset.sum_apply, divergenceVertex_ite_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    LinearMap.zero_apply, Pi.zero_apply, LinearMap.proj_apply, divergenceVertexBrkL_right,
    divergenceVertexFwL_apply, divergenceVertexBwL_apply, divergenceVertexCurvatureL_apply,
    divergenceVertexXL_apply]
  rfl

private theorem divergenceVertexKL_apply (V : Cfg) (L : Forms →ₗ[ℂ] Scalars)
    (K : Tensors) (ψ : Scalars) (p : Forms) (μ : Fin 4) (v : Forms) :
    divergenceVertexKL V L K ψ p μ v = kV (aC S) V v (L v) K ψ p μ := by
  funext x
  simp only [divergenceVertexKL, kV, kK1, kK2, kpsi, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finset.sum_apply, divergenceVertex_ite_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    LinearMap.zero_apply, Pi.zero_apply, LinearMap.proj_apply, divergenceVertexBrkL_right,
    divergenceVertexFwL_apply, divergenceVertexBwL_apply, divergenceVertexTransportL_true,
    divergenceVertexTransportL_false, divergenceVertexXL_apply, divergenceVertexYL_apply]

theorem retainedDivergenceVertexScalarL_apply {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : Tensors) (ψ : Scalars) (p v : Forms) :
    retainedDivergenceVertexScalarL hG d K ψ p v = landauDivergencePsi hG d K ψ p v := by
  have hRow : (LinearMap.pi (divergenceVertexKL d.U (dirichletGaugeFunction S hG d) K ψ p)) v =
      kV (aC S) d.U v (dirichletGaugeFunction S hG d v) K ψ p := by
    funext μ
    exact divergenceVertexKL_apply d.U (dirichletGaugeFunction S hG d) K ψ p μ v
  simp only [retainedDivergenceVertexScalarL, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, divergenceVertexK₀L_apply, hRow, landauDivergencePsi]
  rfl

private theorem retained_divergence_value_only_source_norm (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (β : ℝ) (p : Forms) :
    retainedDivergenceOperatorSourceNorm V w β 0 0 p = landauValueNorm w (-3) p := by
  change landauLocalHolderNorm V w β (-2) (0 : Fin 4 × Fin 4 → Scalars) +
    landauLocalHolderNorm V w β (-2) (0 : Unit → Scalars) + landauValueNorm w (-3) p = _
  simp only [retained_divergence_local_norm_zero V w hw β (-2), zero_add]

private theorem retained_divergence_value_only_current (V : Cfg) (p : Forms) :
    landauDivergenceCurrent V 0 0 p = p := by
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

/-- The four minimisers use the same divergence estimate with a pure
value source furnished by the inverse retained layer form. -/
theorem retained_divergence_minimiser_holder {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (F : Module.End ℂ Forms)
    {δ θ CQ β B BInv : ℝ}
    (hRate : θ / 2 ≤ δ / 8) (hB : 0 ≤ B) (hBInv : 0 ≤ BInv)
    (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (hInv : RetainedPairBlockInverse hG ΩD V F θ BInv)
    (hF : ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ K ψ p,
      retainedDivergenceOperatorResponseNorm V w β (F (landauDivergenceCurrent V K ψ p)) ≤
        B * retainedDivergenceOperatorSourceNorm V w β K ψ p) :
    let H := F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F
    ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      retainedDivergenceOperatorResponseNorm V w β (H (extendLayerData S ν)) ≤
        B * (16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ * BInv) * M := by
  intro H w r hr hrθ hw ν M hM hν
  let p := QseqStar S (fun _ => True) logM V
    (retainedLayerInverseL hG ΩD V F (extendLayerData S ν))
  have hP := retained_divergence_operator_adjoint_average_bound hG ΩD V F
    hRate hBInv hAvg hInv w r hr hrθ hw ν M hM hν
  have hh := hF w (retained_pair_weight_mono (hrθ.trans hRate) hw) 0 0 p
  rw [retained_divergence_value_only_current V, retained_divergence_value_only_source_norm V w hw.1 β] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hP hB).trans_eq (by ring))

/-- One estimate for the four actual Green responses, using their
compressed equations and the solution Hölder estimate. -/
theorem retained_divergence_green_family {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β EL qQ Bsol Bsrc : ℝ}
    (hEL : 1 ≤ EL) (hqQ : 0 ≤ qQ) (hSol : 0 ≤ Bsol) (hBsrc : 0 ≤ Bsrc) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₂ := dirichletDelta2 hG ΩD V J
    let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
    let Ns := retainedDivergenceOperatorSourceNorm V w β
    let Nf := landauFieldNorm V w
    let Ng := retainedDivergenceOperatorGradientNorm V w β
    let B := 2 * Bsrc
    let a := Real.sqrt N * (80 * (S.L : ℝ)^2 * EL + 1)
    let b := 2 + (1 + Real.sqrt N) * qQ
    RetainedPropagatorInvertible hG ΩD V →
    IsUnit (ckern P (T - Cπ)) → IsUnit (ckern P (T - C₁)) → IsUnit (ckern P (T - C₂)) →
    (∀ K ψ p, Nf (F (landauDivergenceCurrent V K ψ p)) ≤ Bsrc * Ns K ψ p) →
    (∀ f, landauValueNorm w (-3) (constraintOp S (fun _ => True) logM V 1 f) ≤
      qQ * landauValueNorm w (-1) f) →
    (∀ (v p : Forms) (J' : Fin 4 → Forms), (∀ μ x, v μ x ∈ G.lieC) →
      (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
      (∀ μ x, x ∈ bondsOf D μ →
        T v μ x = physicalVectorDivergence false (aC S) V J' μ x + p μ x) →
      Ng v ≤ Bsol * (landauValueNorm w (-1) v +
        landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)) +
        (∑ κ, landauLocalHolderNorm V w β (-2) (J' κ)) + landauValueNorm w (-3) p)) →
    (∀ ψ μ, landauLocalHolderNorm V w β (-2) (fun _ : Unit => retainedDivergenceTranslate V μ ψ) ≤
      20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => ψ)) →
    (∀ C ∈ [0, Cπ, C₁, C₂], ∀ v, P v = v →
      RetainedDivergenceCorrectionRepresentation G V w β (C v) (2 * Nf v)) →
    (∀ C ∈ [0, Cπ, C₁, C₂], ∀ v, P v = v → Nf (F (C v)) ≤ (1 / 2) * Nf v) →
    ∀ H ∈ [F, dirichletGpi S hG d, dirichletG1 hG ΩD V J, dirichletGc hG ΩD V J], ∀ K ψ p,
      retainedDivergenceOperatorResponseNorm V w β (H (landauDivergenceCurrent V K ψ p)) ≤
        (B + Bsol * (a * (1 + 2 * B) + b * B)) * Ns K ψ p := by
  intro D P T d F Cπ C₂ C₁ Ns Nf Ng B a b hUnit hπ h₁ hc hF hQ hSolve hTrans hCor hSmall H hH
  have hResponse (C : Module.End ℂ Forms) (hC : C ∈ [0, Cπ, C₁, C₂])
      (hUnitC : IsUnit (ckern P (T - C))) (K : Tensors) (ψ : Scalars) (p : Forms) :
      retainedDivergenceOperatorResponseNorm V w β ((cinv P (T - C)) (landauDivergenceCurrent V K ψ p)) ≤
        (B + Bsol * (a * (1 + 2 * B) + b * B)) * Ns K ψ p := by
    have hVal := retained_divergence_corrected_green_bound hG ΩD V hUnit C
      (b := 1) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) w hw
      (by simpa only [one_mul] using hSmall C hC) hF
    have hGrad := retained_divergence_corrected_green_holder hG ΩD V hV w hw hEL hqQ hSol
      (show 0 ≤ B by dsimp only [B]; positivity) C hUnitC hVal hQ hSolve hTrans (hCor C hC)
    exact (add_le_add (hVal K ψ p) (hGrad K ψ p)).trans_eq (by ring)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl
  · intro K ψ p
    have hZero : T - (0 : Module.End ℂ Forms) = T := sub_zero _
    have hU : IsUnit (ckern P (T - 0)) := hZero.symm ▸ hUnit.2.2
    have h := hResponse 0 (List.mem_cons_self) hU K ψ p
    rw [hZero] at h
    exact h
  · exact hResponse Cπ (by simp) hπ
  · exact hResponse C₁ (by simp) h₁
  · exact hResponse C₂ (by simp) hc

/-- The same constant applies to the four physical layer minimisers. -/
theorem retained_divergence_minimiser_family {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J : Forms) {δ θ CQ β B BInv : ℝ}
    (hRate : θ / 2 ≤ δ / 8) (hB : 0 ≤ B) (hBInv : 0 ≤ BInv)
    (hAvg : RetainedAverageWeighted S hG V δ CQ) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := GsD S hG d.inN logM V 1 d.ΩD (aC_ne S)
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    let Fc := dirichletGc hG ΩD V J
    let Hc := Fc ∘ₗ QseqStar S d.inN logM V ∘ₗ retainedLayerInverseL hG ΩD V Fc
    (∀ Gₛ ∈ [F, Fπ, F₁, Fc], RetainedPairBlockInverse hG ΩD V Gₛ θ BInv) →
    (∀ Gₛ ∈ [F, Fπ, F₁, Fc], ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ K ψ p,
      retainedDivergenceOperatorResponseNorm V w β (Gₛ (landauDivergenceCurrent V K ψ p)) ≤
        B * retainedDivergenceOperatorSourceNorm V w β K ψ p) →
    ∀ H ∈ [dirichletHpi hG ΩD V J, dirichletH1 hG ΩD V J, dirichletH0 hG ΩD V, Hc],
      ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
      ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      retainedDivergenceOperatorResponseNorm V w β (H (extendLayerData S ν)) ≤
        B * (16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ * BInv) * M := by
  intro d F Fπ F₁ Fc Hc hInv hF H hH
  have hResponse (Gₛ : Module.End ℂ Forms) (hGₛ : Gₛ ∈ [F, Fπ, F₁, Fc]) :=
    retained_divergence_minimiser_holder hG ΩD V Gₛ hRate hB hBInv hAvg (hInv Gₛ hGₛ) (hF Gₛ hGₛ)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl
  · exact hResponse Fπ (by simp)
  · exact hResponse F₁ (by simp)
  · exact hResponse F (by simp)
  · exact hResponse Fc (by simp)

/-- Normalise the vertex source using the three canonical vertex estimates. -/
theorem retained_divergence_vertex_source_bound {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : Tensors) (ψ : Scalars) (p v : Forms)
    (w : Bp S → ℝ) {β γ cK cψ cm : ℝ} :
    let u := dirichletGaugeFunction S hG d v
    let k := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (u x)
    let s := landauDivergencePsi hG d K ψ p v
    let m := mTilde (aC S) d.U K ψ p d.J u
    let M := landauFieldNorm d.U w v
    landauLocalHolderNorm d.U w β (-2) k ≤ cK * γ * M →
    landauLocalHolderNorm d.U w β (-2) (fun _ : Unit => s) ≤ cψ * γ * M →
    landauValueNorm w (-3) m ≤ cm * γ * M →
    retainedDivergenceOperatorSourceNorm d.U w β (retainedDivergenceVertexTensorL hG d K v)
      (retainedDivergenceVertexScalarL hG d K ψ p v) (retainedDivergenceVertexValueL hG d K ψ p v) ≤
        (cK + cψ + cm / 2) * γ * M := by
  intro u k s m M hk hs hm
  rw [retainedDivergenceVertexScalarL_apply]
  change landauLocalHolderNorm d.U w β (-2) k +
    landauLocalHolderNorm d.U w β (-2) (fun _ : Unit => s) +
      landauValueNorm w (-3) ((1 / 2 : ℂ) • m) ≤ (cK + cψ + cm / 2) * γ * M
  have hm' : landauValueNorm w (-3) ((1 / 2 : ℂ) • m) ≤ (cm * γ * M) / 2 := by
    apply landauValueNorm_le
    intro i x
    change landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖(1 / 2 : ℂ) • m i x‖ ≤ _
    let t := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
    change t * ‖(1 / 2 : ℂ) • m i x‖ ≤ (cm * γ * M) / 2
    rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    calc
      _ = (1 / 2 : ℝ) * (t * ‖m i x‖) := by ring
      _ ≤ (1 / 2 : ℝ) * (cm * γ * M) :=
        mul_le_mul_of_nonneg_left ((landauValue_sample_le w (-3) m i x).trans hm) (by norm_num)
      _ = (cm * γ * M) / 2 := by ring
  calc
    _ ≤ cK * γ * M + cψ * γ * M + (cm * γ * M) / 2 := add_le_add (add_le_add hk hs) hm'
    _ = ((cK + cψ + cm / 2) * γ) * M := by ring

/-- A common weighted response bound for the two projected covariances,
including their three applications to the current with unit weight. -/
theorem retained_divergence_projected_family {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ θ CQ β B BH BR Bd γ : ℝ} (hRate : θ / 2 ≤ δ / 8) (hθ : 0 ≤ θ)
    (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hBR : 0 ≤ BR) (hBd : 0 ≤ Bd)
    (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (hSize : J = landauDivergenceCurrent V K ψ p)
    (hN : retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K ψ p ≤ 3 * γ) :
    let D := S.ef ⁻¹' ΩD
    let F₁ := dirichletG1 hG ΩD V J
    let Fc := dirichletGc hG ΩD V J
    let H₁ := dirichletH1 hG ΩD V J
    let Hc := Fc ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V Fc
    let R := RsD S hG (fun _ => True) logM V 1 D
    let E := retainedAverageWeightLoss S δ
    let Ns w := retainedDivergenceOperatorSourceNorm V w β
    let Nr w := retainedDivergenceOperatorResponseNorm V w β
    let Ng w := retainedDivergenceOperatorGradientNorm V w β
    let Nf := landauFieldNorm V
    let Fsmall := retainedSecondProjectedGreen hG ΩD V J
    let Ffluct := retainedFluctuationCovariance hG ΩD V J
    B * (1 + 2 * E * BH) ≤ Bd →
    B * (1 + B * BR + 2 * E * BH) ≤ Bd →
    (∀ f, ∀ c : Layer[ΩD], Qseq S (fun _ => True) logM V (F₁ f) c.val ∈ G.lieC) →
    (∀ F ∈ [F₁, Fc], ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ K' ψ' p',
      Nr w (F (landauDivergenceCurrent V K' ψ' p')) ≤ B * Ns w K' ψ' p') →
    (∀ H ∈ [H₁, Hc], ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
      ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      Nr w (H (extendLayerData S ν)) ≤ BH * M) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ v, piF1 hG D v = v →
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (Ds1L (aC S) V v)) ≤ BR * Ng w v) →
    (∀ F ∈ [Fsmall, Ffluct], ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
      ∀ K' ψ' p', Nr w (F (landauDivergenceCurrent V K' ψ' p')) ≤ Bd * Ns w K' ψ' p') ∧
    Nf (fun _ => 1) (Fsmall J) + Nf (fun _ => 1) (Ffluct J) ≤ 6 * Bd * γ ∧
    Ng (fun _ => 1) (Fsmall J) ≤ 3 * Bd * γ ∧ Ng (fun _ => 1) (Ffluct J) ≤ 3 * Bd * γ := by
  intro D F₁ Fc H₁ Hc R E Ns Nr Ng Nf Fsmall Ffluct hBsmall hBfluct hLie hF hH hR
  have hResponse (F : Module.End ℂ Forms) (hFmem : F ∈ [Fsmall, Ffluct]) (w : Bp S → ℝ) (r : ℝ)
      (hr : 0 ≤ r) (hrθ : r ≤ θ / 2) (hw : landauWeightOfRate r w) (K' : Tensors) (ψ' : Scalars)
      (p' : Forms) : Nr w (F (landauDivergenceCurrent V K' ψ' p')) ≤ Bd * Ns w K' ψ' p' := by
    have hw' := retained_pair_weight_mono (hrθ.trans hRate) hw
    have hNonneg := retained_divergence_source_norm_nonneg V w hw.1 β K' ψ' p'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
    rcases hFmem with rfl | rfl
    · exact (retained_divergence_second_projection_bound hG ΩD V J hRate hB hBH hAvg w hr hrθ hw
        (hF Fc (by simp) w hw') (hH Hc (by simp) w r hr hrθ hw) K' ψ' p').trans
          (mul_le_mul_of_nonneg_right hBsmall hNonneg)
    · exact (retained_divergence_fluctuation_projection_bound hG ΩD V J hRate hB hBH hBR hAvg w hr hrθ hw
        hLie (hF F₁ (by simp) w hw') (hH H₁ (by simp) w r hr hrθ hw) (hR w hw') K' ψ' p').trans
          (mul_le_mul_of_nonneg_right hBfluct hNonneg)
  refine ⟨hResponse, ?_⟩
  let w : Bp S → ℝ := fun _ => 1
  have hw : landauWeightOfRate 0 w := retainedLinearisingWeight_one 0 le_rfl
  have hR' (F : Module.End ℂ Forms) (hF' : F ∈ [Fsmall, Ffluct]) :
      Nr w (F J) ≤ 3 * Bd * γ := by
    rw [hSize]
    exact (hResponse F hF' w 0 le_rfl (by positivity) hw K ψ p).trans
      ((mul_le_mul_of_nonneg_left hN hBd).trans_eq (by ring))
  have hPart (F : Module.End ℂ Forms) (hF' : F ∈ [Fsmall, Ffluct]) :
      Nf w (F J) ≤ 3 * Bd * γ ∧ Ng w (F J) ≤ 3 * Bd * γ := by
    have h := hR' F hF'
    have hVal := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) (F J)
    let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have hGrad : 0 ≤ Ng w (F J) := solution_holder_local_norm_nonneg V w hw.1 β (-2) _ y₀
    exact ⟨(le_add_of_nonneg_right hGrad).trans h, (le_add_of_nonneg_left hVal).trans h⟩
  obtain ⟨hSmall, hSmallGrad⟩ := hPart Fsmall (by simp)
  obtain ⟨hFluct, hFluctGrad⟩ := hPart Ffluct (by simp)
  exact ⟨(add_le_add hSmall hFluct).trans_eq (by ring), hSmallGrad, hFluctGrad⟩

private theorem retained_divergence_pair_at_mono {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X J : Forms) {δ Bg θ Bb Bd κ γb CT α₁ γ : ℝ}
    (hγ : 0 ≤ γ) (hBB : Bb ≤ Bd) (h : RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bb κ γb CT α₁ γ) :
    RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bd κ γb CT α₁ γ := by
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  have green {F H : Module.End ℂ Forms} (hF : RetainedPairGreenBound V F H δ Bg Bb γ) :
      RetainedPairGreenBound V F H δ Bg Bd γ := by
    intro w hw f
    have hn := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) (-3) f
    exact ⟨(hF w hw f).1, (hF w hw f).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB hγ) hn)⟩
  have layer {F : Module.End ℂ Forms} (hF : RetainedPairBlockInverse hG ΩD V F θ Bb) :
      RetainedPairBlockInverse hG ΩD V F θ Bd := by
    refine ⟨hF.unit, ?_, ?_⟩
    · intro c p Z hZ
      have hc := c.val.ac_pos
      have hp := p.val.ac_pos
      exact (hF.entry c p Z hZ).trans (by gcongr)
    · intro w r hr ht hw ν M hM hν c
      exact (hF.weighted w r hr ht hw ν M hM hν c).trans (mul_le_mul_of_nonneg_right hBB hM)
  have minimiser {H : (LBond S → Mat) →ₗ[ℂ] Forms} (hH : RetainedPairMinimiserBound ΩD V H θ Bb) :
      RetainedPairMinimiserBound ΩD V H θ Bd := by
    intro w r hr ht hw ν M hM hν
    exact (hH w r hr ht hw ν M hM hν).trans (mul_le_mul_of_nonneg_right hBB hM)
  have quad {L : Module.End ℂ Forms} (hL : RetainedPairQuadraticBounds ΩD L δ Bb γ) :
      RetainedPairQuadraticBounds ΩD L δ Bd γ := by
    constructor
    · intro A i x M hM hLocal
      have ha := vectorBlockSpacing_pos S x
      exact (hL.1 A i x M hM hLocal).trans (by gcongr)
    · intro w hw A
      have hn := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) (-1) A
      exact (hL.2 w hw A).trans (by gcongr)
  obtain ⟨⟨hBase, hπ, h₁, hc, hF, hH, hSer, hFπ, hF₁, hFc⟩,
    ⟨hY, hYπ, hY₁, hYc, hRef⟩, ⟨hHπ, hH₁, hH₀, hJ⟩, hQuad⟩ := h
  exact ⟨⟨hBase, hπ, h₁, hc, hF, hH, hSer, green hFπ, green hF₁, green hFc⟩,
    ⟨layer hY, layer hYπ, layer hY₁, layer hYc, hRef⟩,
    ⟨minimiser hHπ, minimiser hH₁, minimiser hH₀, hJ.trans (mul_le_mul_of_nonneg_right hBB hγ)⟩,
    quad hQuad⟩

/-- Assemble all five conclusions at the fixed physical pair. The shared
constant dominates the Green, layer, and two covariance responses. -/
theorem retained_divergence_operators_at {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bb Bd κ γb CT α₁ β γ CQ B : ℝ}
    (hθ : 0 ≤ θ) (hRate : θ / 2 ≤ δ / 8) (hBg : 0 ≤ Bg) (hγ : 0 ≤ γ)
    (hCQ : 0 ≤ CQ) (hBb : 0 ≤ Bb) (hB : 0 ≤ B) (hBB : Bb ≤ Bd) (hBd : B ≤ Bd) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := GsD S hG d.inN d.log V 1 D (aC_ne S)
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    let Fc := dirichletGc hG ΩD V J
    let R := RsD S hG d.inN d.log V 1 D
    let E := retainedAverageWeightLoss S δ
    let EL := retainedHolderNeighbourConstant S δ
    let BH := B * (16 * (N : ℝ) * CQ * E * Bb)
    let BR := (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL
    let Ns w := retainedDivergenceOperatorSourceNorm V w β
    let Nr w := retainedDivergenceOperatorResponseNorm V w β
    let Ng w := retainedDivergenceOperatorGradientNorm V w β
    RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bb κ γb CT α₁ γ →
    RetainedAverageWeighted S hG V δ CQ →
    Ns (fun _ => 1) K ψ p ≤ 3 * γ →
    BH ≤ Bd → B * (1 + 2 * E * BH) ≤ Bd → B * (1 + B * BR + 2 * E * BH) ≤ Bd →
    (∀ Gₛ ∈ [F, Fπ, F₁, Fc], ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ K' ψ' p',
      Nr w (Gₛ (landauDivergenceCurrent V K' ψ' p')) ≤ B * Ns w K' ψ' p') →
    (∀ f, ∀ c : Layer[ΩD], Qseq S d.inN d.log V (F₁ f) c.val ∈ G.lieC) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ v, piF1 hG D v = v →
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => R (Ds1L (aC S) V v)) ≤ BR * Ng w v) →
    (∀ v, dirichletDeltaPi S hG d v = landauDivergenceCurrent V
      (retainedDivergenceVertexTensorL hG d K v) (retainedDivergenceVertexScalarL hG d K ψ p v)
      (retainedDivergenceVertexValueL hG d K ψ p v)) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ v, piF1 hG D v = v →
      Ns w (retainedDivergenceVertexTensorL hG d K v) (retainedDivergenceVertexScalarL hG d K ψ p v)
        (retainedDivergenceVertexValueL hG d K ψ p v) ≤ landauFieldNorm V w v) →
    RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ := by
  intro D V J d F Fπ F₁ Fc R E EL BH BR Ns Nr Ng hPair hAvg hN hBH hBsmall hBfluct hF hLie hR hId hVtx
  let H₀ := dirichletH0 hG ΩD V
  let Hπ := dirichletHpi hG ΩD V J
  let H₁ := dirichletH1 hG ΩD V J
  let Hc := Fc ∘ₗ QseqStar S d.inN d.log V ∘ₗ retainedLayerInverseL hG ΩD V Fc
  have hY (Gₛ : Module.End ℂ Forms) (hGₛ : Gₛ ∈ [F, Fπ, F₁, Fc]) :
      RetainedPairBlockInverse hG ΩD V Gₛ θ Bb := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hGₛ
    rcases hGₛ with rfl | rfl | rfl | rfl
    · exact hPair.2.1.1
    · exact hPair.2.1.2.1
    · exact hPair.2.1.2.2.1
    · exact hPair.2.1.2.2.2.1
  have hH := retained_divergence_minimiser_family hG ΩD V J hRate hB hBb hAvg hY hF
  have hMem (H : (LBond S → Mat) →ₗ[ℂ] Forms) (h : H ∈ [H₁, Hc]) :
      H ∈ [Hπ, H₁, H₀, Hc] := by
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp h with hh | hh
    · exact List.mem_cons.mpr (Or.inl hh)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)
  have hProjected := retained_divergence_projected_family hG ΩD V J K ψ p hRate hθ hB
    (show 0 ≤ BH by dsimp only [BH, E, retainedAverageWeightLoss]; positivity)
    (show 0 ≤ BR by dsimp only [BR, EL, retainedHolderNeighbourConstant]; positivity)
    (hB.trans hBd) hAvg rfl hN hBsmall hBfluct hLie
    (fun Gₛ hGₛ => hF Gₛ (List.mem_cons_of_mem F (List.mem_cons_of_mem Fπ hGₛ)))
    (fun H hmem => hH H (hMem H hmem))
    hR
  have hPair' := retained_divergence_pair_at_mono hG ΩD U X J hγ hBB hPair
  have hAnalytic := retained_divergence_operator_joint_analytic hG ΩD U X K ψ p hPair'
  unfold RetainedDivergenceOperatorsAt
  dsimp only
  refine ⟨⟨hPair', hAnalytic.1, hAnalytic.2⟩, ?_, ?_, hProjected, ?_⟩
  · intro Gₛ hGₛ w hw K' ψ' p'
    let v := Gₛ (landauDivergenceCurrent V K' ψ' p')
    have hVal := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v
    let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have hGrad : 0 ≤ Ng w v := solution_holder_local_norm_nonneg V w hw.1 β (-2) _ y₀
    have hb := retained_divergence_source_norm_nonneg V w hw.1 β K' ψ' p'
    have h := (hF Gₛ hGₛ w hw K' ψ' p').trans (mul_le_mul_of_nonneg_right hBd hb)
    exact ⟨(le_add_of_nonneg_right hGrad).trans h, (le_add_of_nonneg_left hVal).trans h⟩
  · intro H hmem w r hr ht hw ν M hM hν
    exact (hH H hmem w r hr ht hw ν M hM hν).trans (mul_le_mul_of_nonneg_right hBH hM)
  · refine ⟨retainedDivergenceVertexTensorL hG d K, retainedDivergenceVertexScalarL hG d K ψ p,
      retainedDivergenceVertexValueL hG d K ψ p, fun v => ⟨rfl,
        retainedDivergenceVertexScalarL_apply hG d K ψ p v, rfl, hId v⟩, ?_⟩
    intro w r hr ht hw
    have hw' := retained_pair_weight_mono (ht.trans hRate) hw
    refine ⟨fun v hv => ⟨hVtx w hw' v hv, ?_, hR w hw' v hv⟩, ?_⟩
    · exact retained_divergence_operator_constraint_bound hG V hAvg w hw' v
    · exact retained_divergence_operator_adjoint_average_bound hG ΩD V Fπ hRate (hB.trans hBd) hAvg
        hPair'.2.1.2.1 w r hr ht hw

/-- The second variation and its projected version fit in the same
source estimate as the first variation, with their actual coefficients. -/
theorem retained_divergence_corrections_of_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms)
    (w : Bp S → ℝ) {δ β EL Bg Bh Bph Bb CP γ q : ℝ}
    (hw : landauWeightOfRate (δ / 8) w) (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hBph : 0 ≤ Bph)
    (hBb : 0 ≤ Bb) (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hGlobal : RetainedGlobalGreenClaims hG ΩD V δ Bg)
    (hSrc : RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let L := dirichletDeltaPi S hG d
    let Q := dirichletDelta2 hG ΩD V J
    let Qπ := dirichletDelta2pi hG ΩD V J
    let m := Bb * retainedAverageWeightLoss S δ^2 * γ
    let n := 1 + (4 * Bph + 16 * EL * Bg^2) * Real.sqrt N
    let Nf := landauFieldNorm V w
    RetainedPairQuadraticBounds ΩD Q δ Bb γ →
    (∀ v, piF1 hG D v = v → landauValueNorm w (-1) (dirichletPcal hG d v) ≤ CP * Nf v) →
    m ≤ q → n * m * CP ≤ q →
    (∀ v, piF1 hG D v = v → RetainedDivergenceCorrectionRepresentation G V w β (L v) (q * Nf v)) →
    ∀ C ∈ [0, L, L + Qπ, Q], ∀ v, piF1 hG D v = v →
      RetainedDivergenceCorrectionRepresentation G V w β (C v) (2 * (q * Nf v)) := by
  intro D d L Q Qπ m n Nf hQuad hProjection hm hnm hFirst C hC v hv
  have hvn := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v
  have hmn : 0 ≤ m := by dsimp only [m, retainedAverageWeightLoss]; positivity
  have hnn : 0 ≤ n := by dsimp only [n]; positivity
  have hUnprojected : landauValueNorm w (-3) (Q v) ≤ q * Nf v :=
    ((hQuad.2 w hw v).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hmn)).trans
      (mul_le_mul_of_nonneg_right hm hvn)
  let g := Q (dirichletPcal hG d v)
  let χ := RsD S hG d.inN d.log V 1 D (Gp S hG d.inN d.log V 1 D (Ds1L (aC S) V g))
  obtain ⟨hLie, hId, hχ⟩ :=
    retained_divergence_projected_quadratic_source hG ΩD V hV J v w hw hEL hBg hBph hGlobal hSrc
  have hG' : landauValueNorm w (-3) g ≤ m * (CP * Nf v) :=
    (hQuad.2 w hw (dirichletPcal hG d v)).trans (mul_le_mul_of_nonneg_left (hProjection v hv) hmn)
  have hProjected : RetainedDivergenceCorrectionRepresentation G V w β (Qπ v) (q * Nf v) := by
    refine ⟨0, -χ, g, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun x => (G.lieCSubmodule hG).neg_mem (hLie x), hId, ?_⟩
    exact hχ.trans ((mul_le_mul_of_nonneg_left hG' hnn).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hnm hvn)))
  exact retained_divergence_operator_corrections hG ΩD V J v w hw.1 β _ (mul_nonneg hq hvn)
    (hFirst v hv) hProjected hUnprojected C hC

/-- A quantitative source bound for all corrections supplies both the
normalised equation bound and the needed contraction. -/
theorem retained_divergence_corrected_source_control {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {β Cg q : ℝ} (hCg : 0 ≤ Cg) (hq : q ≤ 1) (hSmall : Cg * (2 * q) ≤ 1 / 2)
    (C : Module.End ℂ Forms) (v : Forms) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let Nf := landauFieldNorm V w
    let Ns := retainedDivergenceOperatorSourceNorm V w β
    (∀ K ψ p, Nf (F (landauDivergenceCurrent V K ψ p)) ≤ Cg * Ns K ψ p) →
    RetainedDivergenceCorrectionRepresentation G V w β (C v) (2 * (q * Nf v)) →
    RetainedDivergenceCorrectionRepresentation G V w β (C v) (2 * Nf v) ∧
    Nf (F (C v)) ≤ (1 / 2) * Nf v := by
  intro F Nf Ns hF hCor
  obtain ⟨K, ψ, p, hK, hψ, hEq, hSize⟩ := hCor
  have hn := landauFieldNorm_nonneg V w (fun y => (hw y).le) v
  refine ⟨⟨K, ψ, p, hK, hψ, hEq, hSize.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hq hn).trans_eq (one_mul _)) (by norm_num)
  · rw [hEq]
    calc
      _ ≤ Cg * Ns K ψ p := hF K ψ p
      _ ≤ Cg * (2 * (q * Nf v)) := mul_le_mul_of_nonneg_left hSize hCg
      _ = (Cg * (2 * q)) * Nf v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hn

/-- Apply the vertex identity with its quantitative bounds in the
physical divergence-source norm. -/
theorem retained_divergence_first_correction_control {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (K : Tensors) (ψ : Scalars) (p v : Forms)
    (w : Bp S → ℝ) {β γ cK cψ cm : ℝ}
    (hAnti : ∀ i j x, K j i x = -K i j x)
    (hK : ∀ i j x, K i j x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) :
    let D := S.ef ⁻¹' ΩD
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let u := dirichletGaugeFunction S hG d v
    let k := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (u x)
    let s := landauDivergencePsi hG d K ψ p v
    let m := mTilde (aC S) V K ψ p J u
    let M := landauFieldNorm V w v
    UnitG' S hG d → UnitMD S hG d →
    (∀ f : Scalars, piF0 hG D f = f →
      piB S hG D (Qpseq S d.inN d.log V f) = Qpseq S d.inN d.log V f) →
    landauLocalHolderNorm V w β (-2) k ≤ cK * γ * M →
    landauLocalHolderNorm V w β (-2) (fun _ : Unit => s) ≤ cψ * γ * M →
    landauValueNorm w (-3) m ≤ cm * γ * M →
    RetainedDivergenceCorrectionRepresentation G V w β (dirichletDeltaPi S hG d v)
      ((cK + cψ + cm / 2) * γ * M) := by
  intro D J d u k s m M hG₀ hM₀ hQ hk hs hm
  obtain ⟨hK', hψ', hId⟩ :=
    retained_divergence_first_correction_source hG ΩD V K ψ p v hAnti hK hψ hG₀ hM₀ hQ
  have hBound := retained_divergence_vertex_source_bound hG d K ψ p v w hk hs hm
  rw [retainedDivergenceVertexScalarL_apply] at hBound
  exact ⟨fun i j x => Complex.I • brk (K i j x) (u x), s, (1 / 2 : ℂ) • m, hK', hψ', hId, hBound⟩

/-- The Green coefficient is uniform in the sequence with lattice ratio L. -/
def retainedDivergenceGreenBoundConstant (L N : ℕ) (EL qQ Bg Bh Bsol : ℝ) : ℝ :=
  let B := 2 * (80 * (L : ℝ)^2 * EL * (Bg + Bh))
  let a := Real.sqrt N * (80 * (L : ℝ)^2 * EL + 1)
  let b := 2 + (1 + Real.sqrt N) * qQ
  B + Bsol * (a * (1 + 2 * B) + b * B)

/-- The coefficient dominating the pair, Green, layer and covariance bounds. -/
def retainedDivergenceBoundConstant (N : ℕ) (Bb B CQ E BR : ℝ) : ℝ :=
  let BH := B * (16 * (N : ℝ) * CQ * E * Bb)
  max (max 1 (max Bb B)) (max BH (B * (1 + B * BR + 2 * E * BH)))

set_option maxRecDepth 4096 in
/-- From the physical propagator, the solution estimate and the three
vertex estimates, obtain all five conclusions with the common constant. -/
theorem retained_divergence_operators_of_physical_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (hWide : S.IsWide ΩD) (U : Cfg) (X : Forms)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg Bh Bph θ Bb κ γb CT α₁ β γ CQ CP Bsol cK cψ cm q : ℝ}
    (hθ : 0 ≤ θ) (hRate : θ / 2 ≤ δ / 8) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hBph : 0 ≤ Bph)
    (hγ : 0 ≤ γ) (hCQ : 0 ≤ CQ) (hBb : 0 ≤ Bb) (hSol : 0 ≤ Bsol)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hRM : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := GsD S hG d.inN d.log V 1 D (aC_ne S)
    let T := DeltaAD S hG d.inN d.log V 1 D (aC_ne S)
    let P := piF1 hG D
    let EL := retainedHolderNeighbourConstant S δ
    let E := retainedAverageWeightLoss S δ
    let qQ := retainedAverageEntryConstant (N := N) S δ CQ
    let Cg := 80 * (S.L : ℝ)^2 * EL * (Bg + Bh)
    let B := retainedDivergenceGreenBoundConstant S.L N EL qQ Bg Bh Bsol
    let BR := (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL
    let Bd := retainedDivergenceBoundConstant N Bb B CQ E BR
    let m := Bb * E^2 * γ
    let n := 1 + (4 * Bph + 16 * EL * Bg^2) * Real.sqrt N
    1 ≤ EL → (cK + cψ + cm / 2) * γ ≤ q → m ≤ q → n * m * CP ≤ q → Cg * (2 * q) ≤ 1 / 2 →
    RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bb κ γb CT α₁ γ →
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    (∀ i x, V i x ∈ G.complexified) →
    RetainedGlobalGreenClaims hG ΩD V δ Bg → RetainedAverageWeighted S hG V δ CQ →
    (∀ f : Scalars, piF0 hG D f = f →
      piB S hG D (Qpseq S d.inN d.log V f) = Qpseq S d.inN d.log V f) →
    (∀ v, P v = v → ∀ c : Layer[ΩD], Qseq S d.inN d.log V v c.val ∈ G.lieC) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w →
      RetainedDivergenceSourcesClaims hG ΩD V w β EL Bg Bh Bph) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w →
      ∀ μ s, landauLocalHolderNorm V w β (-2)
        (fun _ : Unit => retainedDivergenceOrientedTranslate V μ false s) ≤
        20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => s)) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ v, P v = v →
      landauValueNorm w (-1) (dirichletPcal hG d v) ≤ CP * landauFieldNorm V w v) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ v, P v = v →
      let u := dirichletGaugeFunction S hG d v
      let k := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (u x)
      let s := landauDivergencePsi hG d K ψ p v
      let m := mTilde (aC S) V K ψ p J u
      let M := landauFieldNorm V w v
      landauLocalHolderNorm V w β (-2) k ≤ cK * γ * M ∧
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => s) ≤ cψ * γ * M ∧
      landauValueNorm w (-3) m ≤ cm * γ * M) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ (v p' : Forms) (J' : Fin 4 → Forms),
      (∀ μ x, v μ x ∈ G.lieC) → (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
      (∀ μ x, x ∈ bondsOf D μ →
        T v μ x = physicalVectorDivergence false (aC S) V J' μ x + p' μ x) →
      retainedDivergenceOperatorGradientNorm V w β v ≤ Bsol *
        (landauValueNorm w (-1) v +
          landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)) +
          (∑ κ, landauLocalHolderNorm V w β (-2) (J' κ)) + landauValueNorm w (-3) p')) →
    RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ := by
  intro D V J d F T P EL E qQ Cg B BR Bd m n hEL hVsmall hm hnm hCsmall
    hPair hCurrent hV hGlobal hAvg hQscalar hQvector hSources hBack hPre hParts hSchauder
  have hEL₀ : 0 ≤ EL := zero_le_one.trans hEL
  have hqQ : 0 ≤ qQ := by dsimp only [qQ, retainedAverageEntryConstant, retainedAverageWeightLoss]; positivity
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hB : 0 ≤ B := by dsimp only [B, retainedDivergenceGreenBoundConstant]; positivity
  have hBR : 0 ≤ BR := by dsimp only [BR]; positivity
  let BH := B * (16 * (N : ℝ) * CQ * E * Bb)
  have hBB : Bb ≤ Bd := (le_max_left Bb B).trans ((le_max_right 1 _).trans (le_max_left _ _))
  have hBd : B ≤ Bd := (le_max_right Bb B).trans ((le_max_right 1 _).trans (le_max_left _ _))
  have hBH : BH ≤ Bd := (le_max_left _ _).trans (le_max_right _ _)
  have hBfluct : B * (1 + B * BR + 2 * E * BH) ≤ Bd := (le_max_right _ _).trans (le_max_right _ _)
  have hBsmall : B * (1 + 2 * E * BH) ≤ Bd := by
    apply le_trans _ hBfluct
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (mul_nonneg hB hBR)) le_rfl) hB
  have hU : RetainedPropagatorInvertible hG ΩD V := hPair.1.1
  have hAnti i j x : K j i x = -K i j x := hCurrent.2.1 j i x
  have hN := retained_divergence_operator_current_bound V J β γ K ψ p hCurrent
  have equation (v : Forms) :=
    retained_divergence_first_correction_source hG ΩD V K ψ p v hAnti hCurrent.1 hCurrent.2.2.1
      hU.1 hU.2.1 hQscalar
  have hGreen0 := retained_pair_green_field_norm hG hGlobal
  have hGreen (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w) :=
    retained_divergence_operator_uncorrected_bound hG ΩD V w hw.1 hEL hBg hBh (hSources w hw) (hGreen0 w hw)
  have hFirst (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w) (v : Forms) (hv : P v = v) :
      RetainedDivergenceCorrectionRepresentation G V w β (dirichletDeltaPi S hG d v)
        (q * landauFieldNorm V w v) := by
    obtain ⟨hk, hs, hm⟩ := hParts w hw v hv
    obtain ⟨K', ψ', p', hK', hψ', hEq, hN'⟩ :=
      retained_divergence_first_correction_control hG ΩD V K ψ p v w hAnti hCurrent.1 hCurrent.2.2.1
        hU.1 hU.2.1 hQscalar hk hs hm
    exact ⟨K', ψ', p', hK', hψ', hEq,
      hN'.trans (mul_le_mul_of_nonneg_right hVsmall (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v))⟩
  have hResponse (F' : Module.End ℂ Forms)
      (hF' : F' ∈ [F, dirichletGpi S hG d, dirichletG1 hG ΩD V J, dirichletGc hG ΩD V J])
      (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w) (K' : Tensors) (ψ' : Scalars) (p' : Forms) :
      retainedDivergenceOperatorResponseNorm V w β (F' (landauDivergenceCurrent V K' ψ' p')) ≤
        B * retainedDivergenceOperatorSourceNorm V w β K' ψ' p' := by
    have hCorrections := retained_divergence_corrections_of_pair hG ΩD V hV J w hw hEL₀ hBg hBph
      hBb hγ hq hGlobal (hSources w hw) hPair.2.2.2 (hPre w hw) hm hnm (hFirst w hw)
    have hControl (C : Module.End ℂ Forms) (hC : C ∈ [0, dirichletDeltaPi S hG d,
        dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J, dirichletDelta2 hG ΩD V J])
        (v : Forms) (hv : P v = v) :=
      retained_divergence_corrected_source_control hG ΩD V w hw.1 hCg hq₁ hCsmall C v
        (hGreen w hw) (hCorrections C hC v hv)
    exact retained_divergence_green_family hG ΩD V hV J w hw.1 hEL hqQ hSol hCg
      hU hPair.1.2.1 hPair.1.2.2.1 hPair.1.2.2.2.1 (hGreen w hw)
      (retained_divergence_operator_constraint_bound hG V hAvg w hw)
      (hSchauder w hw) (fun ψ' μ => ((hSources w hw).translate μ ψ').2)
      (fun C hC v hv => (hControl C hC v hv).1) (fun C hC v hv => (hControl C hC v hv).2)
      F' hF' K' ψ' p'
  refine retained_divergence_operators_at hG ΩD U X K ψ p hθ hRate hBg hγ hCQ hBb hB hBB hBd
    hPair hAvg hN hBH hBsmall hBfluct hResponse ?_ ?_ ?_ ?_
  · intro f c
    exact hQvector _ (P_cinv (piF1_idem hG D) f) c
  · intro w hw v hv
    exact retained_divergence_RDs_holder hG ΩD hWide V hV w hw.1 hRM hEL₀ hBg (hSources w hw)
      (hBack w hw) v (by rw [← hv]; exact QLieC.piF1_mem hG D v)
  · intro v
    rw [retainedDivergenceVertexScalarL_apply]
    simp only [retainedDivergenceVertexTensorL, retainedDivergenceVertexValueL, LinearMap.smul_apply,
      LinearMap.comp_apply, retainedDivergenceMtildeL, LinearMap.coe_mk, AddHom.coe_mk]
    exact (equation v).2.2
  · intro w hw v hv
    obtain ⟨hk, hs, hm⟩ := hParts w hw v hv
    change retainedDivergenceOperatorSourceNorm V w β (retainedDivergenceVertexTensorL hG d K v)
      (retainedDivergenceVertexScalarL hG d K ψ p v) (retainedDivergenceVertexValueL hG d K ψ p v) ≤
      landauFieldNorm V w v
    have h := retained_divergence_vertex_source_bound hG d K ψ p v w
      (β := β) (γ := γ) (cK := cK) (cψ := cψ) (cm := cm) hk hs hm
    have hv₀ : 0 ≤ landauFieldNorm V w v := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) v
    have hSmall := (mul_le_mul_of_nonneg_right (hVsmall.trans hq₁) hv₀).trans_eq (one_mul _)
    exact h.trans hSmall

omit [NeZero N] in
/-- The transport bounds of the regular moved chart cover the two
determining regions in the solution estimate. -/
theorem retained_divergence_solution_transports (V : Cfg)
    (hV : ∀ y : Bp S, VectorBlockTransports S V y 2) : RetainedSolutionTransports V := by
  intro y j x hx γ hp hγ Z
  apply hV y x γ _ hp hγ Z
  left
  rcases hx with hx | hx
  · exact (Blocks.dinf_comm x y.1).trans_lt hx
  · have h : Blocks.dinf x y.1 ≤ Blocks.half S.L j := dinf_le_half S hx
    unfold Blocks.half at h
    have hPow := pow_pos S.Lpos j
    change Blocks.dinf x y.1 < S.L ^ j
    omega

/-- Select the current cutoff after the Hölder exponent and all Green
coefficients, with room for the background part of the Schur perturbation. -/
theorem retained_divergence_select_current_cutoff
    {cPair γb Cg C₁ CSchur Bg cV m n CP : ℝ}
    (hPair : 0 < cPair) (hγb : 0 < γb) (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁)
    (hCSchur : 0 ≤ CSchur) (hBg : 0 ≤ Bg) (hV : 0 ≤ cV) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hCP : 0 ≤ CP) :
    ∃ cDiv q : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 0 ≤ q ∧ q ≤ 1 ∧ Cg * (2 * q) ≤ 1 / 2 ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ cDiv →
      C₁ * γ ≤ 1 / 2 ∧ CSchur * (2 * C₁ * Bg * γ) ≤ γb / 8 ∧
        cV * γ ≤ q ∧ m * γ ≤ q ∧ n * (m * γ) * CP ≤ q := by
  let q := 1 / (4 * (Cg + 1))
  let c := 1 + cV + m + n * m * CP
  let b := 2 * CSchur * C₁ * Bg
  have hq : 0 < q := by dsimp only [q]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let cut := min cPair (min (q / c) (min (1 / (2 * (C₁ + 1))) (γb / (8 * (b + 1)))))
  have hCut : 0 < cut := by dsimp only [cut]; positivity
  have hCut' : cut ≤ cPair := min_le_left _ _
  have hq₁ : q ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 4 * (Cg + 1) by positivity)).mpr
    linarith
  have hCgq : Cg * (2 * q) ≤ 1 / 2 := by
    have hqE : q * (4 * (Cg + 1)) = 1 := div_mul_cancel₀ _ (show 0 < 4 * (Cg + 1) by positivity).ne'
    nlinarith only [hq.le, hqE]
  refine ⟨cut, q, hCut, hCut', hq.le, hq₁, hCgq, ?_⟩
  intro γ hγ hγcut
  have hγ' := hγcut.trans (min_le_right cPair _)
  have hγc := (le_div_iff₀ hc).1 (hγ'.trans (min_le_left _ _))
  have hγ'' := hγ'.trans (min_le_right _ _)
  have hγC₁ := (le_div_iff₀ (show 0 < 2 * (C₁ + 1) by positivity)).1
    (hγ''.trans (min_le_left _ _))
  have hγB := (le_div_iff₀ (show 0 < 8 * (b + 1) by positivity)).1
    (hγ''.trans (min_le_right _ _))
  refine ⟨by nlinarith only [hγ, hγC₁], ?_, ?_, ?_, ?_⟩
  · have he : CSchur * (2 * C₁ * Bg * γ) = b * γ := by dsimp only [b]; ring
    rw [he]
    nlinarith only [hγ, hγB]
  · have h : cV ≤ c := by dsimp only [c]; linarith only [hm, mul_nonneg (mul_nonneg hn hm) hCP]
    exact (mul_le_mul_of_nonneg_right h hγ).trans (by simpa only [mul_comm] using hγc)
  · have h : m ≤ c := by dsimp only [c]; linarith only [hV, mul_nonneg (mul_nonneg hn hm) hCP]
    exact (mul_le_mul_of_nonneg_right h hγ).trans (by simpa only [mul_comm] using hγc)
  · have h : n * m * CP ≤ c := by dsimp only [c]; linarith only [hV, hm]
    calc
      _ = (n * m * CP) * γ := by ring
      _ ≤ c * γ := mul_le_mul_of_nonneg_right h hγ
      _ ≤ q := by simpa only [mul_comm] using hγc

/-- Both signed transport estimates and the divergence-source Green
bounds at the actual moved background. -/
theorem retained_divergence_sources_of_moved_chart {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) {α δ β B₀ Bβ B'₀ B'β : ℝ}
    (hU : LatticeKappa.IsGField G U) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hR : 21 * S.L ≤ S.R) (hM : 2 ≤ S.mM) (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegA S.toDomSeq (truncD S (S.ef ⁻¹' ΩD) X) α)
    (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hLog : 32 * Real.log S.L / δ ≤ ((S.R * S.L^S.mM : ℕ) : ℝ))
    (hSep : S.toContSeq.r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let EL := retainedHolderNeighbourConstant S δ
    (∀ i x, V i x ∈ G.complexified) →
    (∀ j, 0 < j → j ≤ S.k →
      LatticePaths.PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    PhysicalPropagatorBounds hG ΩD U V δ β β B₀ Bβ B'₀ B'β →
    ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w →
      RetainedDivergenceSourcesClaims hG ΩD V w β EL
        (retainedGlobalBoundConstant S δ B₀) (retainedGlobalMixedHolderConstant S δ B₀ B'₀)
        (retainedGlobalSourceHolderConstant S δ B₀ Bβ) ∧
      ∀ μ s, landauLocalHolderNorm V w β (-2)
        (fun _ : Unit => retainedDivergenceOrientedTranslate V μ false s) ≤
        20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm V w β (-2) (fun _ : Unit => s) := by
  intro V EL hV hPlaq hProp w hw
  let Y := truncD S (S.ef ⁻¹' ΩD) X
  have hMove : expMul 1 Y U = V := by
    funext μ x
    change expU ((Complex.I * 1) • Y μ x) * U μ x = expU (Complex.I • Y μ x) * U μ x
    rw [mul_one]
  have hUnit μ x := G.unitary (U μ x) (hU μ x)
  have hSq : (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) :=
    (show (S.L : ℝ)^2 ≤ 8 * (S.L : ℝ)^2 by nlinarith only [sq_nonneg (S.L : ℝ)]).trans hRM
  have hV' : ∀ i x, expMul 1 Y U i x ∈ G.complexified := by rwa [hMove]
  have hPlaq' : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound (expMul 1 Y U) (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2) := by rwa [hMove]
  have hProp' : PhysicalPropagatorBounds hG ΩD U (expMul 1 Y U) δ β β B₀ Bβ B'₀ B'β := by rwa [hMove]
  have hSrc := retained_divergence_sources hG U Y hWide hR hM hUnit hα hReg hV' hPlaq' hProp'
    hδ hβ hβ₁ hB₀ hBβ hB'₀ hLog hSep hSq w hw
  rw [hMove] at hSrc
  refine ⟨hSrc, ?_⟩
  intro μ s
  have h := retained_divergence_translate_oriented_holder U Y hUnit hα hReg hPlaq'
    hδ hβ hβ₁.le hRM w hw μ false s
  change landauLocalHolderNorm (expMul 1 Y U) w β (-2)
    (fun _ : Unit => retainedDivergenceOrientedTranslate (expMul 1 Y U) μ false s) ≤
    20 * (S.L : ℝ)^2 * EL * landauLocalHolderNorm (expMul 1 Y U) w β (-2) (fun _ : Unit => s) at h
  rwa [hMove] at h

/-- Apply the supported solution estimate at order minus two with the
constraint coefficient of the actual retained average. -/
theorem retained_divergence_solution_of_chart {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (ΩD : Set Torus) (U V : Cfg) {δ β B₀ Bβ B'₀ B'β CQ cS : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) (hB₀ : 0 ≤ B₀) (hCQ : 3 ≤ CQ)
    (hWide : S.IsWide ΩD)
    (hRM : max (4 * (S.L : ℝ)^2) (max (S.toContSeq.r1 (1 / 2) (δ / 2))
      (32 * Real.log S.L / δ)) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ))
    (hTorus : 16 ≤ ellT S.L S.mT)
    (hProp : PhysicalPropagatorBounds hG ΩD U V δ β β B₀ Bβ B'₀ B'β)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hSmall : cS ≤ retainedVectorSchauderGaugeCutoff N)
    (hGauge : RetainedPairSmallCubeGauges G V cS) (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hAvg : RetainedAverageWeighted S hG V δ CQ) :
    let D := S.ef ⁻¹' ΩD
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let qQ := retainedAverageEntryConstant (N := N) S δ CQ
    let Bsol := retainedSolutionHolderConstant S.L N δ β qQ (retainedGlobalBoundConstant S δ B₀)
    0 ≤ Bsol ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (δ / 8) w → ∀ (v p : Forms) (J : Fin 4 → Forms),
      (∀ μ x, v μ x ∈ G.lieC) → (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
      (∀ μ x, x ∈ bondsOf D μ → T v μ x = physicalVectorDivergence false (aC S) V J μ x + p μ x) →
      retainedDivergenceOperatorGradientNorm V w β v ≤ Bsol *
        (landauValueNorm w (-1) v + landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 =>
          Dfw (aC S) V i.1 (v i.2)) + (∑ κ, landauLocalHolderNorm V w β (-2) (J κ)) +
          landauValueNorm w (-3) p) := by
  intro D T qQ Bsol
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 1 ≤ retainedAverageWeightLoss S δ := by
    unfold retainedAverageWeightLoss
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (Real.one_le_exp (by positivity))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hCQ' : 1 ≤ CQ := by linarith only [hCQ]
  have hqQ : 1 ≤ qQ := by
    change 1 ≤ 32 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ ^ 2
    calc
      1 ≤ (32 : ℝ) * 1 * 1 * 1^2 := by norm_num
      _ ≤ _ := by gcongr
  have hGfine : RetainedPairSmallCubeGauges G V (retainedVectorSchauderGaugeCutoff N) := by
    intro y j hj x hx Q
    obtain ⟨u, A, hu, hA, hGrad⟩ := hGauge y hj x hx
    refine ⟨u, A, hu, ?_, ?_⟩
    · intro μ z hz hz'
      obtain ⟨hLie, he, hSize⟩ := hA μ z hz hz'
      exact ⟨hLie, he, hSize.trans hSmall⟩
    · intro μ ν z hz hzμ hzν hzμν
      exact (hGrad μ ν z hz hzμ hzν hzμν).trans hSmall
  have hCI := InteriorSchauder.CI_nonneg hβ hβ₁
  have hBg : 0 ≤ retainedGlobalBoundConstant S δ B₀ := by
    unfold retainedGlobalBoundConstant Summation.ContSeq.c1
    positivity
  refine ⟨?_, ?_⟩
  · dsimp only [Bsol, retainedSolutionHolderConstant, retainedSolutionCurvatureConstant]
    have := hqQ.trans' (by norm_num : (0 : ℝ) ≤ 1)
    positivity
  · intro w hw v p J hv hvD hEq
    have hCons (f : Forms) := retained_divergence_operator_constraint_bound hG V hAvg w hw f
    have h := retained_solution_holder hG hGc hconn ΩD U V δ β β β B₀ Bβ B'₀ B'β qQ (-2) w
      hδ hβ hβ₁ hqQ (by norm_num) (by norm_num) hB₀ hWide hRM hTorus hw hProp hV
      hGfine (retained_divergence_solution_transports V hTrans)
      (by simpa only [show (-2 : ℝ) - 1 = -3 by norm_num, show (-2 : ℝ) + 1 = -1 by norm_num] using hCons)
      v p J hv hvD hEq
    simpa only [retainedDivergenceOperatorGradientNorm, show (-2 : ℝ) - 1 = -3 by norm_num,
      show (-2 : ℝ) + 1 = -1 by norm_num] using h

end

end CoreLean.WalkLocal
