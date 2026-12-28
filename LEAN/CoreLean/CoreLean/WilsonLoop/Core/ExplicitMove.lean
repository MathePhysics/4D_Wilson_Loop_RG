module

public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.WilsonLoop.Core.NormsContinuous

@[expose] public section

/-!
# The explicit conditions of a transformed pair and of the pairs near a pair

Core, `def:evaluation-pairs`, (E1)–(E4). The conditions of a pair hold for its transforms by `G`, with the transformed forms; and they hold, with larger bounds, for the pairs
which have the same gauge field and the same forms `K`, `ψ`, and whose forms `A'` and `p` are close to those of the pair.

* `ExplicitConditions.gauge`, `LayerGauges.gauge`: the transforms by `G`.
* `ExplicitConditions.eventually`: the pairs near a pair.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {βd CJ CJ' Br : ℝ}
  {d d' ρ₀ ρ₁ ρ₀' ρ₁' : ℕ → ℝ} {Ub U : Config N (SequenceAverages.N0 S)} {J A p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)}

section Gauge

variable {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The normalised norm of a plaquette is invariant under `G`. -/
private theorem hs_plaq_gauge (hu : ∀ x, u x ∈ G.carrier) (V : Config N (SequenceAverages.N0 S)) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    hs (((CoreLean.plaq (V.gauge u) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
      hs (((CoreLean.plaq V μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
  have e : (((CoreLean.plaq (V.gauge u) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
      Ad (u x) (((CoreLean.plaq V μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    rw [plaq_gauge]
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, GaugeGroup.hs_Ad (hu x)]

omit [NeZero N] in
/-- The differences along a shortest path are invariant under `G`. -/
private theorem norm_holder_gauge (hu : ∀ x, u x ∈ G.carrier) (V : Config N (SequenceAverages.N0 S)) (f : Form0 N (SequenceAverages.N0 S))
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsShortest x x' γ) :
    ‖Ad ((V.gauge u).hol γ) (Ad (u x') (f x')) - Ad (u x) (f x)‖ = ‖Ad (V.hol γ) (f x') - f x‖ := by
  have he : endpt x γ = x' := by rw [SFBounds.endpt_eq_pend]; exact hγ.2.1
  have hh := RegularAverages.hol_gauge V u γ x (SFBounds.chain_of_isPath γ x hγ.1)
  rw [he] at hh
  rw [hh, Ad_gauge, ← Ad_sub, GaugeGroup.opNorm_Ad (hu x)]

/-- **The explicit conditions hold for the transforms by `G`.** -/
theorem ExplicitConditions.gauge (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A K ψ p)
    (hu : ∀ x, u x ∈ G.carrier) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (Ub.gauge u) (AdF1 u J) (U.gauge u) (AdF1 u A) (AdF2 u K) (AdF0 u ψ) (AdF1 u p) where
  rep μ x hx := by
    change u x * Ub μ x * (u (x + unit _ μ))⁻¹ = expU ((Complex.I * aC S) • Ad (u x) (A μ x)) * (u x * U μ x * (u (x + unit _ μ))⁻¹)
    rw [h.rep μ x hx, ← Ad_smul, ← expU_conj]
    group
  real_mem μ x := G.carrier.mul_mem (G.carrier.mul_mem (hu _) (h.real_mem μ x)) (G.carrier.inv_mem (hu _))
  pair_mem μ x := G.complexified.mul_mem (G.complexified.mul_mem (hc (hu _)) (h.pair_mem μ x)) (G.complexified.inv_mem (hc (hu _)))
  form_mem μ x hx := GaugeGroup.Ad_mem_lieC hG (hc (hu x)) (h.form_mem μ x hx)
  plaq_real i x hi μ ν hμ hP := (hs_plaq_gauge hu U μ ν x).trans_le (h.plaq_real i x hi μ ν hμ hP)
  plaq_pair i x hi μ ν hμ hP := (hs_plaq_gauge hu Ub μ ν x).trans_le (h.plaq_pair i x hi μ ν hμ hP)
  form_sup i x hi μ hx := (congrArg (sp S.L S.k i * ·) (GaugeGroup.opNorm_Ad (hu x) (A μ x))).trans_le (h.form_sup i x hi μ hx)
  form_grad i x hi μ ν hP := by
    have e : Transports.gradU (aC S) (U.gauge u) (AdF1 u A) (μ, ν) x = Ad (u x) (Transports.gradU (aC S) U A (μ, ν) x) := congrFun (Dfw_gauge (aC S) U u μ (A ν)) x
    rw [e, GaugeGroup.opNorm_Ad (hu x)]
    exact h.form_grad i x hi μ ν hP
  K_mem μ ν x hμ hP := GaugeGroup.Ad_mem_lieC hG (hc (hu x)) (h.K_mem μ ν x hμ hP)
  ψ_mem x hx := GaugeGroup.Ad_mem_lieC hG (hc (hu x)) (h.ψ_mem x hx)
  p_mem μ x hx := GaugeGroup.Ad_mem_lieC hG (hc (hu x)) (h.p_mem μ x hx)
  K_skew μ ν x hμ hP := by
    change Ad (u x) (K ν μ x) = -Ad (u x) (K μ ν x)
    rw [h.K_skew μ ν x hμ hP]
    unfold Ad
    rw [mul_neg, neg_mul]
  second μ x hx := by
    rw [Ds2_gauge, D0_gauge]
    change Ad (u x) (J μ x) = Ad (u x) _ + Ad (u x) _ + Ad (u x) _
    rw [h.second μ x hx]
    unfold Ad
    rw [mul_add, mul_add, add_mul, add_mul]
  K_sup i x hi μ ν hμ hP := (congrArg (sp S.L S.k i ^ 2 * ·) (GaugeGroup.opNorm_Ad (hu x) (K μ ν x))).trans_le (h.K_sup i x hi μ ν hμ hP)
  K_holder i x hi μ ν x' γ hμ hb hx hd hγ :=
    (congrArg (fun r => sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * r)) (norm_holder_gauge hu U (K μ ν) hγ)).trans_le (h.K_holder i x hi μ ν x' γ hμ hb hx hd hγ)
  ψ_sup i x hi hx := (congrArg (sp S.L S.k i ^ 2 * ·) (GaugeGroup.opNorm_Ad (hu x) (ψ x))).trans_le (h.ψ_sup i x hi hx)
  ψ_holder i x hi x' γ hb hx hd hγ :=
    (congrArg (fun r => sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * r)) (norm_holder_gauge hu U ψ hγ)).trans_le (h.ψ_holder i x hi x' γ hb hx hd hγ)
  p_sup i x hi μ hx := (congrArg (sp S.L S.k i ^ 3 * ·) (GaugeGroup.opNorm_Ad (hu x) (p μ x))).trans_le (h.p_sup i x hi μ hx)

omit [NeZero N] in
/-- A gauge of the field on a set gives one of its transform by `G`. -/
theorem HasGaugeOn.gauge {n : ℕ} [NeZero n] {a s r : ℝ} {V : Config N n} {B : Set (Fin 4 → ℤ)} (h : HasGaugeOn G a V B s r) {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) : HasGaugeOn G a (V.gauge u) B s r := by
  obtain ⟨v, A, h1, h2⟩ := h
  refine ⟨fun z => v z * ⟨u (ofs 0 z), hu _⟩⁻¹, A, fun μ z hz hz' => ⟨(h1 μ z hz hz').1, ?_, (h1 μ z hz hz').2.2⟩, h2⟩
  have e : ofs (0 : Site n) (z + Pi.single μ 1) = ofs 0 z + unit n μ := by rw [ofs_add_single, one_smul]
  rw [← (h1 μ z hz hz').2.1]
  change ((v z : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (u (ofs 0 z))⁻¹) * (u (ofs 0 z) * V μ (ofs 0 z) * (u (ofs 0 z + unit n μ))⁻¹) *
    ((v (z + Pi.single μ 1) : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (u (ofs 0 (z + Pi.single μ 1)))⁻¹)⁻¹ = _
  rw [e]
  group

omit [NeZero N] in
/-- **The gauges on the cubes exist for the transforms by `G`.** -/
theorem LayerGauges.gauge {r : ℕ → ℝ} (h : LayerGauges S G Br Ω j X r U) (hu : ∀ x, u x ∈ G.carrier) : LayerGauges S G Br Ω j X r (U.gauge u) :=
  ⟨fun i hi B hB => (h.box_class i hi B hB).gauge hu, fun B hB hB' => (h.box_top B hB hB').gauge hu⟩

end Gauge

/-- **The explicit conditions hold for the pairs near a pair**, with larger bounds: the gauge field and the forms `K`, `ψ` are those of the pair, and the forms `A'` and `p`
depend continuously on a parameter. -/
theorem ExplicitConditions.eventually {Λ : Type*} [TopologicalSpace Λ] {z₀ : Λ} (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A K ψ p)
    (h₀ : ∀ i ≤ j, d i * ρ₀ i < d' i * ρ₀' i) (h₁ : ∀ i ≤ j, d i * ρ₁ i < d' i * ρ₁' i) (h₂ : ∀ i ≤ j, d i * (ρ₀ i / CJ) < d' i * (ρ₀' i / CJ'))
    {𝒰 : Λ → Config N (SequenceAverages.N0 S)} {𝒥 𝒜 𝓅 : Λ → Form1 N (SequenceAverages.N0 S)} (hU : ∀ z μ x, 𝒰 z μ x ∈ G.complexified)
    (hA : ∀ z μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒜 z μ x ∈ G.lieC) (hp : ∀ z μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝓅 z μ x ∈ G.lieC)
    (hrep : ∀ z μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒰 z μ x = expU ((Complex.I * aC S) • 𝒜 z μ x) * U μ x)
    (hsec : ∀ z μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝒥 z μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + 𝓅 z μ x)
    (cA : ∀ μ x, ContinuousAt (fun z => 𝒜 z μ x) z₀) (cp : ∀ μ x, ContinuousAt (fun z => 𝓅 z μ x) z₀)
    (eA : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → 𝒜 z₀ μ x = A μ x) (ep : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → 𝓅 z₀ μ x = p μ x) :
    ∀ᶠ z in 𝓝 z₀, ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ' (𝒰 z) (𝒥 z) U (𝒜 z) K ψ (𝓅 z) := by
  -- the configuration `e^{ia₀A'}U` on the whole lattice, whose plaquettes in `X` are those of the pair
  let 𝒱 : Λ → Config N (SequenceAverages.N0 S) := fun z μ x => expU ((Complex.I * aC S) • 𝒜 z μ x) * U μ x
  have cV : ∀ μ x, ContinuousAt (fun z => 𝒱 z μ x) z₀ := fun μ x =>
    ((continuous_expU.continuousAt (x := (Complex.I * aC S) • 𝒜 z₀ μ x)).comp (f := fun z => (Complex.I * aC S) • 𝒜 z μ x) ((cA μ x).fun_const_smul _)).mul continuousAt_const
  have hplaq : ∀ z μ ν x, PlaqIn (RetainedSmallField.fineSet S X) μ ν x → CoreLean.plaq (𝒰 z) μ ν x = CoreLean.plaq (𝒱 z) μ ν x := fun z μ ν x hP =>
    plaq_congr_in (fun κ y hy => hrep z κ y hy) hP
  have hplaq₀ : ∀ μ ν x, PlaqIn (RetainedSmallField.fineSet S X) μ ν x → CoreLean.plaq (𝒱 z₀) μ ν x = CoreLean.plaq Ub μ ν x := fun μ ν x hP =>
    plaq_congr_in (fun κ y hy => by rw [h.rep κ y hy, ← eA κ y hy]) hP
  have H1 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ ν, InLayer S Ω j i x → PlaqIn (RetainedSmallField.fineSet S X) μ ν x → μ ≠ ν →
      hs (((CoreLean.plaq (𝒱 z) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) < d' i * ρ₀' i * (a0 S / sp S.L S.k i) ^ 2 := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_all.2 fun ν => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hP => eventually_imp_distrib_left.2 fun hμ => ?_
    have c1 : ContinuousAt (fun z => CoreLean.plaq (𝒱 z) μ ν x) z₀ := by
      simp only [CoreLean.plaq_eq]
      exact (((cV μ x).mul (cV ν _)).mul (cV μ _).inv).mul (cV ν x).inv
    have c2 : ContinuousAt (fun z => hs (((CoreLean.plaq (𝒱 z) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1)) z₀ :=
      continuous_hs.continuousAt.comp ((Units.continuous_val.continuousAt.comp c1).sub continuousAt_const)
    refine c2.tendsto.eventually_lt_const ?_
    rw [hplaq₀ μ ν x hP]
    exact (h.plaq_pair i x hi μ ν hμ hP).trans_lt (mul_lt_mul_of_pos_right (h₀ i (Nat.le_of_lt_succ i.2)) (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos _)) 2))
  have H2 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ, InLayer S Ω j i x → x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → sp S.L S.k i * ‖𝒜 z μ x‖ < d' i * ρ₁' i := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_imp_distrib_left.2 fun hi => eventually_imp_distrib_left.2 fun hx => ?_
    have c1 : ContinuousAt (fun z => sp S.L S.k i * ‖𝒜 z μ x‖) z₀ := continuousAt_const.mul (cA μ x).norm
    refine c1.tendsto.eventually_lt_const ?_
    rw [eA μ x hx]
    exact (h.form_sup i x hi μ hx).trans_lt (h₁ i (Nat.le_of_lt_succ i.2))
  have H3 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ ν, InLayer S Ω j i x → PlaqIn (RetainedSmallField.fineSet S X) μ ν x →
      sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (𝒜 z) (μ, ν) x‖ < d' i * ρ₁' i := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_all.2 fun ν => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hP => ?_
    have c1 : ContinuousAt (fun z => Transports.gradU (aC S) U (𝒜 z) (μ, ν) x) z₀ :=
      (((continuousAt_const.mul (cA ν _)).mul continuousAt_const).sub (cA ν x)).const_smul (aC S)⁻¹
    have c2 : ContinuousAt (fun z => sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (𝒜 z) (μ, ν) x‖) z₀ := continuousAt_const.mul c1.norm
    refine c2.tendsto.eventually_lt_const ?_
    have e : Transports.gradU (aC S) U (𝒜 z₀) (μ, ν) x = Transports.gradU (aC S) U A (μ, ν) x := by
      change Dfw (aC S) U μ (𝒜 z₀ ν) x = Dfw (aC S) U μ (A ν) x
      unfold Dfw
      rw [eA ν x ⟨hP.1, hP.2.2.1⟩, eA ν _ ⟨hP.2.1, hP.2.2.2⟩]
    rw [e]
    exact (h.form_grad i x hi μ ν hP).trans_lt (h₁ i (Nat.le_of_lt_succ i.2))
  have H4 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin (j + 1)) x μ, InLayer S Ω j i x → IsInteriorBond S (RetainedSmallField.fineSet S X) μ x →
      sp S.L S.k i ^ 3 * ‖𝓅 z μ x‖ < d' i * (ρ₀' i / CJ') := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun μ => eventually_imp_distrib_left.2 fun hi => eventually_imp_distrib_left.2 fun hx => ?_
    have c1 : ContinuousAt (fun z => sp S.L S.k i ^ 3 * ‖𝓅 z μ x‖) z₀ := continuousAt_const.mul (cp μ x).norm
    refine c1.tendsto.eventually_lt_const ?_
    rw [ep μ x hx]
    exact (h.p_sup i x hi μ hx).trans_lt (h₂ i (Nat.le_of_lt_succ i.2))
  filter_upwards [H1, H2, H3, H4] with z k1 k2 k3 k4
  exact
    { rep := hrep z
      real_mem := h.real_mem
      pair_mem := hU z
      form_mem := hA z
      plaq_real := fun i x hi μ ν hμ hP => (h.plaq_real i x hi μ ν hμ hP).trans (mul_le_mul_of_nonneg_right (h₀ i hi.le).le (sq_nonneg _))
      plaq_pair := fun i x hi μ ν hμ hP => by
        rw [hplaq z μ ν x hP]
        exact (k1 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ ν hi hP hμ).le
      form_sup := fun i x hi μ hx => (k2 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ hi hx).le
      form_grad := fun i x hi μ ν hP => (k3 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ ν hi hP).le
      K_mem := h.K_mem
      ψ_mem := h.ψ_mem
      p_mem := hp z
      K_skew := h.K_skew
      second := hsec z
      K_sup := fun i x hi μ ν hμ hP => (h.K_sup i x hi μ ν hμ hP).trans (h₂ i hi.le).le
      K_holder := fun i x hi μ ν x' γ hμ hb hx hd hγ => (h.K_holder i x hi μ ν x' γ hμ hb hx hd hγ).trans (h₂ i hi.le).le
      ψ_sup := fun i x hi hx => (h.ψ_sup i x hi hx).trans (h₂ i hi.le).le
      ψ_holder := fun i x hi x' γ hb hx hd hγ => (h.ψ_holder i x hi x' γ hb hx hd hγ).trans (h₂ i hi.le).le
      p_sup := fun i x hi μ hx => (k4 ⟨i, Nat.lt_succ_of_le hi.le⟩ x μ hi hx).le }

end CoreLean.WilsonLoop

end
