module

public import CoreLean.WilsonLoop.Core.BoundaryMoveFn
public import CoreLean.WilsonLoop.Core.TrivialPairMembership
public import CoreLean.WilsonLoop.ForMathlib.Analysis.LocallyConvex.FiniteDimensional

@[expose] public section

/-!
# The `𝐑`-terms of a density as terms of finer scales

`prop:r-potentials` (Core, `BALABAN_CORE.tex`): "The terms of a family of `𝐑`-terms are such functions, a family of the width `0` being one
of the width `3`". A term `𝐑(X, ·)` of a family with the properties `RTermFamily.IsBounded` satisfies the hypotheses `FinerTerm` of the
proposition at the background of a step.

* `RTermFamily.onPairs`, `RTermFamily.pairSet`: the term and its domain, read at the pairs on the lattice.
* `RTermFamily.IsBounded.onPairs_congr`, `onPairs_gauge`, `analyticAt_onPairs`: what the term reads, its invariance, and its holomorphy.
* `RTermFamily.IsBounded.trivTerm`: the properties at the pairs near the trivial pair (`lem:trivial-coordinates`(i)).
* `StepPairRead`: a pair of the step over the domain `X^{∼3}`; `RTermRead`: the background.
* `RTermFamily.stepFn`: the term as a function of the form of the move; `RTermFamily.IsBounded.formReads`, `formFam`: the hypotheses
  `reads` and `term` of `cor:layer-r-potentials` (`LayerSetting`); `RTermFamily.IsBounded.fieldFam`: the family at the background.
* `RTermFamily.IsBounded.finerTerm`: the statement.
-/

open Set Filter
open scoped Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- An interior bond of a set of sites is an interior bond of every larger set. -/
theorem isInteriorBond_of_mem_innerBondsIn {Y : Finset Fine} {W : Set Fine} (hY : (Y : Set Fine) ⊆ W) {b : Fin 4 × Fine}
    (hb : b ∈ innerBondsIn Y) : IsInteriorBond S W b.1 b.2 := by
  have h1 := mem_bondsIn.1 (innerBondsIn_subset_bondsIn Y hb)
  exact ⟨⟨hY h1.1, hY h1.2⟩, fun ν hν => ⟨plaqIn_mono S hY (plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).1).swap,
    plaqIn_mono S hY (plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).2).swap⟩⟩

namespace RTermFamily

variable {π : CubeGrid (SequenceAverages.N0 S)} (R : RTermFamily N π) (Xc : Finset π.Idx)

/-- The term `𝐑(X, ·)` at the restriction of a pair on the lattice to the set `X^{∼w}` of the term. -/
def onPairs (q : Cfg × Forms) : ℂ := R Xc (pairRestrict (R.sites Xc) q)

/-- The pairs on the lattice whose restriction lies in the domain of the term. -/
def pairSet : Set (Cfg × Forms) := {q | pairRestrict (R.sites Xc) q ∈ R.domain Xc}

variable {R Xc} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ}

omit [NeZero N] in
/-- **What the term reads**: the configuration at the bonds of a set which contains `X^{∼w}`, the second entry at its interior bonds. -/
theorem IsBounded.onPairs_congr (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) {W : Set Fine}
    (hW : (R.sites Xc : Set Fine) ⊆ W) {q q' : Cfg × Forms} (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q.1 μ x = q'.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S W μ x → q.2 μ x = q'.2 μ x) :
    (q ∈ R.pairSet Xc ↔ q' ∈ R.pairSet Xc) ∧ R.onPairs Xc q = R.onPairs Xc q' :=
  hR.interior_local Xc hX _ _ ⟨funext fun b => h1 _ _ ⟨hW (mem_bondsIn.1 b.2).1, hW (mem_bondsIn.1 b.2).2⟩,
    fun _ hb => h2 _ _ (isInteriorBond_of_mem_innerBondsIn hW hb)⟩

/-- **The invariance**: the same value at a real pair and at a pair which is its transform on `X^{∼w}`. -/
theorem IsBounded.onPairs_gauge (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) {W : Set Fine}
    (hW : (R.sites Xc : Set Fine) ⊆ W) {q q' : Cfg × Forms} (hq : q ∈ R.pairSet Xc) (hr : IsRealPair G q) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q'.1 μ x = q.1.gauge u μ x)
    (h2 : ∀ μ x, IsInteriorBond S W μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) : R.onPairs Xc q' = R.onPairs Xc q :=
  (hR.onPairs_congr hX hW (q' := (q.1.gauge u, fun μ x => Ad (u x) (q.2 μ x))) h1 h2).2.trans
    (hR.gauge_invariant Xc hX _ hq (fun _ => ⟨hr.cfg _ _, hr.second _ _⟩) u hu)

omit [NeZero N] in
/-- **The holomorphy along a family of pairs on the lattice** which depends analytically on a parameter and stays in the domain. -/
theorem IsBounded.analyticAt_onPairs (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {φ : V → Cfg × Forms} {v₀ : V}
    (h1 : ∀ μ x, AnalyticAt ℂ (fun v => ((φ v).1 μ x : Mat)) v₀) (h2 : ∀ μ x, AnalyticAt ℂ (fun v => (φ v).2 μ x) v₀)
    (h3 : ∀ᶠ v in 𝓝 v₀, φ v ∈ R.pairSet Xc ∧ ∀ μ x, (φ v).1 μ x ∈ G.complexified ∧ (φ v).2 μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun v => R.onPairs Xc (φ v)) v₀ := by
  have ha : AnalyticAt ℂ (fun v => (pairRestrict (R.sites Xc) (φ v)).toAmbient) v₀ :=
    AnalyticAt.prod (AnalyticAt.pi fun b => h1 _ _) (AnalyticAt.pi fun b => h2 _ _)
  exact HolomorphicAlongFamilies.analyticAt_comp (hR.holomorphicAlong Xc hX) (ψ := fun v => pairRestrict (R.sites Xc) (φ v))
    (ha.eventually_analyticAt.mono fun _ h => h.differentiableAt) (h3.mono fun _ h => ⟨h.1, fun _ => h.2 _ _⟩)

/-- **The properties of the term at the pairs near the trivial pair**, the hypothesis of `prop:finer-second-order`. The domain of the term
contains the pairs which are joined to real pairs within `𝔈_j(X^{∼3}; θρ)`, and the trivial pair is a root. -/
theorem IsBounded.trivTerm (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) {hG : G.LieInput} {Q : PairSetting hG S}
    {ρ : StepRadii} {𝓡 : Set (Root S N)} {Y : Set Torus} (hY : (R.sites Xc : Set Fine) ⊆ fineSet S Y) {j : ℕ} {Ω : ℕ → Set Torus}
    (hcont : ∀ (P : PairData S N) (F : BaseForms N S), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = j → P.Ω = Ω → P.X = Y → (P.Ub, P.J) ∈ R.pairSet Xc)
    (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : ρ.IsValid N S.L)
    (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c) (hj : j + 1 ≤ S.k) {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) (hk' : j + 1 ≤ k')
    (hΩ : Ω 0 = Set.univ) (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) :
    TrivTerm hG Y j Q.βd (ρ.trivWeights S.L j) (R.pairSet Xc) (R.onPairs Xc) (ϱ * Real.exp (-κ * π.linSize Xc)) := by
  have hmem : ∀ P : QCoord hG S, semZ hG S Y j Q.βd (ρ.trivWeights S.L j) P < 1 →
      (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG) ∈ R.pairSet Xc := fun P hP => by
    obtain ⟨F, hF⟩ := joined_quint (Q := Q) hComplex hL hM hρ h0 hc hj h𝓡 hk' hΩ hanti hP
    exact hcont _ F hF rfl rfl rfl
  have hE : ∀ i P, evQ hG S i P ∈ G.lieC := fun i P => (P i).2
  have hKm : ∀ (P : QCoord hG S) μ ν x, prK hG S P μ ν x ∈ G.lieC := fun P μ ν x =>
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hE _ P) (hE _ P))
  have hbase : ∀ (P : QCoord hG S) μ x, P.toQuint.base (aC S) μ x ∈ G.complexified := fun P =>
    expMul_mem (aC S) hG (fun _ _ => G.complexified.one_mem) fun _ _ => hE _ P
  have hcfg : ∀ (P : QCoord hG S) μ x, P.toQuint.cfg (aC S) μ x ∈ G.complexified := fun P =>
    expMul_mem (aC S) hG (hbase P) fun _ _ => hE _ P
  have hsec : ∀ (P : QCoord hG S) μ x, P.toQuint.second (aC S) hG μ x ∈ G.lieC := fun P μ x =>
    (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (hE _ P)
      (Ds2_mem (aC S) hG (fun _ _ => G.complexified.one_mem) (hKm P) μ x)) (current_mem_lieC (aC S) hG (hcfg P) μ x))
      (current_mem_lieC (aC S) hG (hbase P) μ x)) (PairTerms.D0_mem_at hG (aC S) (hbase P) (hE _ P) (hE _ P))
  refine ⟨hmem, fun P hP => ?_, fun P hP => hR.norm_le Xc hX _ (hmem P hP), fun q hq q' _ hr u hu h1 h2 => hR.onPairs_gauge hX hY hq hr hu h1 h2⟩
  have hl : ∀ i, AnalyticAt ℂ (fun P : QCoord hG S => evQ hG S i P) P := fun i =>
    (LinearMap.toContinuousLinearMap (evQ hG S i)).analyticAt P
  have hKa : ∀ μ ν x, AnalyticAt ℂ (fun P : QCoord hG S => prK hG S P μ ν x) P := fun μ ν x =>
    ((hl (Sum.inr (Sum.inr (Sum.inl (μ, ν, x))))).sub (hl (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))))).fun_const_smul (c := (1 / 2 : ℂ))
  have hb : ∀ μ x, AnalyticAt ℂ (fun P : QCoord hG S => ((P.toQuint.base (aC S) μ x : GLN) : Mat)) P := fun μ x =>
    analyticAt_expMul (hl _) analyticAt_const
  have hc' : ∀ μ x, AnalyticAt ℂ (fun P : QCoord hG S => ((P.toQuint.cfg (aC S) μ x : GLN) : Mat)) P := fun μ x =>
    analyticAt_expMul (hl _) (hb μ x)
  refine hR.analyticAt_onPairs hX hc' (fun μ x => ?_) ?_
  · have hJ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hc') μ) x
    have hJ' := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hb) μ) x
    exact ((((hl _).add (analyticAt_Ds2 (fun _ _ => analyticAt_const) hKa μ x)).add hJ).sub hJ').add (analyticAt_D0 (hb μ x) fun _ => hl _)
  · have h4 := ((semZ hG S Y j Q.βd (ρ.trivWeights S.L j)).continuous_of_finiteDimensional.tendsto P).eventually (gt_mem_nhds hP)
    exact h4.mono fun P' h => ⟨hmem P' h, fun μ x => ⟨hcfg P' μ x, hsec P' μ x⟩⟩

end RTermFamily

/-! ### The family of the moves of the step -/

/-- **A pair of the step over the domain `Y` of a term at scale `j ≤ n`** (`lem:step-pairs`): the pair `P` at scale `n + 1` is a pair of the
constructions with the radii `ρ⁺` on a set which contains `Y`, joined to real pairs; its gauge field satisfies (E2) for the scale `j`; and the fields of the moves
have numbers less than `t_* ≤ ρ_{2,n}`. -/
structure StepPairRead {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (P : PairData S N) (n j : ℕ)
    (Ω : ℕ → Set Torus) (Y : Set Torus) (ts : ℝ) : Prop where
  complexified : G.carrier ≤ G.complexified
  L_le : 28 ≤ S.L
  M_le : 1 ≤ S.mM
  valid : ρ.IsValid N S.L
  n_lt : n + 1 ≤ S.k
  j_le : j ≤ n
  pair : ∃ F, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)
  separated : P.IsSeparated
  scale : P.j = n + 1
  zero : Ω 0 = Set.univ
  anti : ∀ i < j, Ω (i + 1) ⊆ Ω i
  sequence : ∀ i ≤ j, Ω i ⊆ P.Ω i
  domain : Y ⊆ P.X
  gauges : LayerGauges S G Q.Br Ω j Y (fun i => ρ.θ * ρ.ρ₀ i) P.U
  ts_le : ts ≤ ρ.ρ₂ n

/-- **The background of a step on the domain `Y` of a term**: the pair of the minimal configuration `U` with its current. -/
structure RTermRead {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (P : PairData S N) (n j : ℕ)
    (Ω : ℕ → Set Torus) (Y : Set Torus) (U : Cfg) (ts : ℝ) : Prop extends StepPairRead Q ρ 𝓡 P n j Ω Y ts where
  config : P.Ub = U
  gauge : P.U = U
  current : P.J = CoreLean.current (aC S) hG U

/-- The moved pair over `P` with a form `𝐇` and the function `ψ' = 0`, on the lattice. -/
def stepPair (hG : G.LieInput) (P : PairData S N) (H : Forms) : Cfg × Forms :=
  (expMul (aC S) H P.Ub, movedSecond S hG P.Ub P.J H 0)

section Step

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {n j : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Y : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {ts : ℝ}

/-- The moved pair is joined to real pairs within `𝔈_j(Y; θρ)`. -/
theorem StepPairRead.joined {A : Forms} {t : ℝ} (h : StepPairRead Q ρ 𝓡 P n j Ω Y ts) (hA : ∀ ν x, A ν x ∈ G.lieC) (ht : t < ts)
    (hF : FieldBounds S Y n P.U Q.βd t A) :
    ∃ F, JoinedToReal G (formedSet Q ρ 𝓡 .strict) (⟨j, Ω, Y, (stepPair hG P A).1, (stepPair hG P A).2, P.U⟩, F) := by
  obtain ⟨F₀, hF₀⟩ := h.pair
  have h0 : 0 ≤ ρ.ρ₂ n := hF.nonneg.trans (ht.le.trans h.ts_le)
  have h1 := hF₀.move_formedSet h.complexified h.L_le h.M_le h.valid h.separated h.n_lt h.scale h.j_le (Ω := Ω) (X := Y)
    ⟨h.j_le.trans ((Nat.le_succ n).trans_eq h.scale.symm), h.zero, h.anti, h.sequence, h.domain⟩ h.gauges (A := A) (ψ' := 0) ⟨hA, fun x => (G.lieCSubmodule hG).zero_mem, hF.mono_h (ht.le.trans h.ts_le),
      by rw [show sup0On S Y (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
          le_antisymm ((supOn_le_iff le_rfl).2 fun x _ => (norm_zero (E := Mat)).le) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]
         exact h0,
      by rw [show holder0On S Y n P.U Q.βd (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
          le_antisymm ((holderNormOn_le_iff (f := fun _ : Unit => (0 : Form0 N (SequenceAverages.N0 S))) le_rfl).2 fun _ x x' γ _ _ _ _ => by
            simp [Ad]) holderNormOn_nonneg, mul_zero]
         exact h0⟩
  have e : P.move hG j Ω Y A 0 = ⟨j, Ω, Y, (stepPair hG P A).1, (stepPair hG P A).2, P.U⟩ := by
    unfold PairData.move
    rw [DirectAction.move_eq_expMul]
    rfl
  exact ⟨_, e ▸ h1⟩

omit [NeZero N] in
/-- At the background the moved pair is the pair of `e^{ia₀𝐇}U` with its current. -/
theorem stepPair_background (h1 : P.Ub = U) (h2 : P.J = CoreLean.current (aC S) hG U) (H : Forms) : stepPair hG P H = movePair hG U H := by
  unfold stepPair movePair
  rw [h1, h2, movedSecond_current]

end Step

namespace RTermFamily

variable {π : CubeGrid (SequenceAverages.N0 S)} {R : RTermFamily N π} {Xc : Finset π.Idx}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ}
  {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {n j : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Y : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {ts : ℝ}

/-- **The term as a function of the form of the move** over the pair `P`; the form is projected onto `𝔤^c`. -/
def stepFn (hG : G.LieInput) (R : RTermFamily N π) (Xc : Finset π.Idx) (P : PairData S N) (H : Forms) : ℂ :=
  R.onPairs Xc (stepPair hG P (projF hG S H))

/-- The term reads the form at the sites of its domain. -/
theorem IsBounded.formReads (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) (hY : (R.sites Xc : Set Fine) ⊆ fineSet S Y) :
    FormReads Y (R.stepFn hG Xc P) := fun H H' h => by
  have h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, expMul (aC S) (projF hG S H) P.Ub μ x = expMul (aC S) (projF hG S H') P.Ub μ x :=
    fun μ x hx => expMul_congr (by rw [projF_apply, projF_apply, h μ x hx.1])
  refine (hR.onPairs_congr hX hY h1 fun μ x hx => ?_).2
  show movedSecond S hG P.Ub P.J (projF hG S H) 0 μ x = movedSecond S hG P.Ub P.J (projF hG S H') 0 μ x
  rw [movedSecond_zero, movedSecond_zero, current_congr_interior hG h1 hx]

/-- **The family of the moves of the step** (`cor:layer-r-potentials`): the term is holomorphic and bounded at the moved pairs over `P`, for
the forms with numbers less than `t_*`, if the second entry of the pair has values in `𝔤^c`. -/
theorem IsBounded.formFam (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) (h : StepPairRead Q ρ 𝓡 P n j Ω Y ts)
    (hJ : ∀ μ x, P.J μ x ∈ G.lieC)
    (hcont : ∀ (P : PairData S N) (F : BaseForms N S), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = j → P.Ω = Ω → P.X = Y → (P.Ub, P.J) ∈ R.pairSet Xc) :
    FormFam hG S Y n Q.βd P.U ts (R.stepFn hG Xc P) (ϱ * Real.exp (-κ * π.linSize Xc)) := by
  have hmem : ∀ A : Forms, (∀ ν x, A ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Y n P.U Q.βd t A → stepPair hG P A ∈ R.pairSet Xc :=
    fun A hA t ht hF => by
      obtain ⟨F, hF'⟩ := h.joined hA ht hF
      exact hcont _ F hF' rfl rfl rfl
  have hPU : ∀ μ x, P.Ub μ x ∈ G.complexified := by
    obtain ⟨F, hF⟩ := h.pair
    exact hF.mem.2.pair_mem
  refine ⟨fun A hA t ht hF => ?_, fun A hA t ht hF => ?_⟩
  swap
  · unfold stepFn
    rw [projF_of_mem hA]
    exact hR.norm_le Xc hX _ (hmem A hA t ht hF)
  -- the forms near `A`
  obtain ⟨C, hC, hb⟩ := exists_fieldBounds_le (N := N) S Y n P.U Q.βd
  have hcontA : Tendsto (fun A' : Forms => ‖projF hG S (A' - A)‖) (𝓝 A) (𝓝 0) := by
    have h3 : Continuous fun A' : Forms => ‖projF hG S (A' - A)‖ := ((projF hG S).continuous.comp (continuous_id.sub continuous_const)).norm
    have h4 := h3.tendsto A
    simpa only [sub_self, map_zero, norm_zero] using h4
  have hδ : 0 < (ts - t) / 2 / (C + 1) := by have := sub_pos.2 ht; positivity
  have hproj : ∀ (A' : Forms) ν x, projF hG S A' ν x ∈ G.lieC := fun A' ν x => (JacZ.projC hG (A' ν x)).2
  have hcfg : ∀ (A' : Forms) μ x, expMul (aC S) (projF hG S A') P.Ub μ x ∈ G.complexified := fun A' =>
    expMul_mem (aC S) hG hPU (hproj A')
  have hsec : ∀ (A' : Forms) μ x, movedSecond S hG P.Ub P.J (projF hG S A') 0 μ x ∈ G.lieC := fun A' μ x => by
    rw [movedSecond_zero]
    exact (G.lieCSubmodule hG).add_mem (hJ μ x)
      ((G.lieCSubmodule hG).sub_mem (current_mem_lieC (aC S) hG (hcfg A') μ x) (current_mem_lieC (aC S) hG hPU μ x))
  have hpa : ∀ μ x, AnalyticAt ℂ (fun A' : Forms => projF hG S A' μ x) A := fun μ x =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((projF hG S).analyticAt A) μ) x
  have hca : ∀ μ x, AnalyticAt ℂ (fun A' : Forms => ((expMul (aC S) (projF hG S A') P.Ub μ x : GLN) : Mat)) A := fun μ x =>
    analyticAt_expMul (hpa μ x) analyticAt_const
  refine hR.analyticAt_onPairs hX (φ := fun A' => stepPair hG P (projF hG S A')) hca (fun μ x => ?_)
    ((hcontA.eventually (gt_mem_nhds hδ)).mono fun A' h3 => ⟨?_, fun μ x => ⟨hcfg A' μ x, hsec A' μ x⟩⟩)
  · show AnalyticAt ℂ (fun A' : Forms => movedSecond S hG P.Ub P.J (projF hG S A') 0 μ x) A
    simp only [movedSecond_zero]
    exact analyticAt_const.add ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hca) μ) x).sub analyticAt_const)
  · have e : projF hG S A' = A + projF hG S (A' - A) := by rw [map_sub, projF_of_mem hA]; abel
    refine hmem _ (hproj A') (t + (ts - t) / 2) (by linarith only [ht]) ?_
    rw [e]
    refine hF.add ((hb _).mono_h ?_)
    have h4 := (lt_div_iff₀ (by positivity : 0 < C + 1)).1 h3
    linarith only [h4, norm_nonneg (projF hG S (A' - A))]

/-- **The family of the moves of the step at the background** (`prop:r-potentials`(c)): the term is holomorphic and bounded at the pairs of
`e^{ia₀𝐀}U` with its current, for the fields with numbers less than `t_*`. -/
theorem IsBounded.fieldFam (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : Xc ∈ Cubes.domains π.num) (h : RTermRead Q ρ 𝓡 P n j Ω Y U ts)
    (hcont : ∀ (P : PairData S N) (F : BaseForms N S), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = j → P.Ω = Ω → P.X = Y → (P.Ub, P.J) ∈ R.pairSet Xc) :
    FieldFam hG S Y n Q.βd U ts (R.pairSet Xc) (R.onPairs Xc) (ϱ * Real.exp (-κ * π.linSize Xc)) := by
  have hU : ∀ μ x, U μ x ∈ G.complexified := by
    obtain ⟨F, hF⟩ := h.pair
    exact h.config ▸ hF.mem.2.pair_mem
  have hF := hR.formFam hX h.toStepPairRead (fun μ x => by rw [h.current]; exact current_mem_lieC (aC S) hG hU μ x) hcont
  have hs := stepPair_background (hG := hG) h.config h.current
  have e : R.stepFn hG Xc P = moveFn hG U (R.onPairs Xc) := funext fun H => congrArg _ (hs _)
  rw [h.gauge, e] at hF
  refine ⟨hF.holo, fun A hA t ht hb => ?_, fun A hA t ht hb => ?_⟩
  · have h1 := hF.bound A hA t ht hb
    unfold moveFn at h1
    rwa [projF_of_mem hA] at h1
  · obtain ⟨F, hF'⟩ := h.joined (fun ν x => G.lie_subset_lieC (hA ν x)) ht (by rw [h.gauge]; exact hb)
    have h1 := hcont _ F hF' rfl rfl rfl
    rwa [← hs]

end RTermFamily

/-! ### The hypotheses of the proposition -/

/-- **One number for the weights of all finer scales**: `Λ ≥ 2³¹√N L³C_J/(c r₀)` for a lower bound `r₀` of the radii. -/
theorem StepRadii.trivWeights_le {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (hc : 0 < ρ.c) (hc1 : ρ.c ≤ 1) {r₀ : ℝ} (h0 : 0 < r₀) {j : ℕ}
    (hj : r₀ ≤ ρ.ρ₀ j) (hj' : r₀ ≤ ρ.ρ₀ (j + 1)) {Λ : ℝ} (hΛ : 2 ^ 31 * Real.sqrt N * (S.L : ℝ) ^ 3 * ρ.CJ / (ρ.c * r₀) ≤ Λ) :
    (ρ.trivWeights S.L j).Le N Λ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hsq : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcr : 0 < ρ.c * r₀ := mul_pos hc h0
  -- a weight `a/(c'ρ)` with `a ≤ 2³¹√N L³C_J` and `cr₀ ≤ c'ρ`
  have key : ∀ {a b t : ℝ}, 0 ≤ a → 0 ≤ t → ρ.c * r₀ ≤ b → t * a ≤ 2 ^ 31 * Real.sqrt N * (S.L : ℝ) ^ 3 * ρ.CJ →
      t * ((a / b).toNNReal : ℝ) ≤ Λ := fun {a b t} ha ht hb h => by
    have hb0 : 0 < b := hcr.trans_le hb
    rw [Real.coe_toNNReal _ (div_nonneg ha hb0.le), ← mul_div_assoc]
    exact (div_le_div₀ (by positivity) h hcr hb).trans hΛ
  have h3 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
  have h23 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hs3 : (S.L : ℝ) ^ 3 ≤ Real.sqrt N * (S.L : ℝ) ^ 3 * ρ.CJ := by
    have h1 := le_mul_of_one_le_left (pow_pos hL0 3).le hsq
    exact h1.trans (le_mul_of_one_le_right (by positivity) hρ.one_le_CJ)
  have hs3' : (S.L : ℝ) ^ 3 * ρ.CJ ≤ Real.sqrt N * (S.L : ℝ) ^ 3 * ρ.CJ := by
    rw [mul_assoc (Real.sqrt N)]; exact le_mul_of_one_le_left (by positivity) hsq
  have hr1 : ρ.c * r₀ ≤ ρ.ρ₂ j := mul_le_mul_of_nonneg_left hj hc.le
  have hr2 : ρ.c * r₀ ≤ ρ.ρ₂ (j + 1) := mul_le_mul_of_nonneg_left hj' hc.le
  have hr3 : ρ.c * r₀ ≤ ρ.ρ₀ (j + 1) := (mul_le_of_le_one_left h0.le hc1).trans hj'
  refine ⟨(div_pos (by positivity) hcr).trans_le hΛ, key zero_le_one (by norm_num) hr1 ?_, key (sq_nonneg _) (by norm_num) hr2 ?_,
    key (by positivity) (by positivity) hr3 ?_, key (by positivity) (by norm_num) hr3 ?_⟩
  · linarith only [h3, hs3]
  · linarith only [h23, hs3, h3]
  · exact le_of_eq (by ring)
  · linarith only [hs3', (by positivity : 0 ≤ (S.L : ℝ) ^ 3 * ρ.CJ)]

section Finer

open WalkFamilies

variable {n : ℕ} {hn : n ≤ S.k} {i : FinerIdx hn} {R : RTermFamily N (FinerIdx.grid hn i.1)}
  {𝔘 : (X : Finset (FinerIdx.grid hn i.1).Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ}
  {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

/-- The set `X^{∼w}` of a term, `w ∈ {0, 3}`, lies in `X^{∼3}`. -/
theorem RTermFamily.IsBounded.sites_subset (hR : R.IsBounded G 𝔘 r ϱ κ) : (R.sites i.2 : Set Fine) ⊆ fineSet S i.dom := fun x hx =>
  i.mem_dom_iff.2 (Cubes.enlargeIter_mono_left (by rcases hR.width_eq with h | h <;> omega) _ (CubeGrid.mem_unionSites.1 (Finset.mem_coe.1 hx)))

/-- **The `𝐑`-terms are such functions** (`prop:r-potentials`): a term `𝐑_j(X, ·)`, `1 ≤ j ≤ n`, of a family with the properties of
`def:other-terms`(i), whose domain contains the pairs of `𝔈_j(X^{∼3}; θρ)`, satisfies the hypotheses on the terms of
`prop:r-potentials` at the background `U` of the step, with the bound `ϱ_je^{-κd_j(X)}`, if `X^{∼3}` satisfies (a) and (b) there. -/
theorem RTermFamily.IsBounded.finerTerm (hR : R.IsBounded G 𝔘 r ϱ κ) (hX : i.2 ∈ Cubes.domains (FinerIdx.grid hn i.1).num)
    (h1 : 1 ≤ (i.1 : ℕ)) {m : MoveNums} (h : RTermRead Q ρ 𝓡 P n i.1 Ω i.dom U m.ts)
    (hcont : ∀ (P : PairData S N) (F : BaseForms N S), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = i.1 → P.Ω = Ω → P.X = i.dom → (P.Ub, P.J) ∈ R.pairSet i.2)
    (h0 : ∀ l, 0 < ρ.ρ₀ l) (hc : 0 < ρ.c) (hw : (i.1 : ℕ) < n → (ρ.trivWeights S.L i.1).Le N m.Λ)
    {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) (hk' : n ≤ k')
    (hint : ∀ x ∈ RetainedSmallField.fineSet S i.dom, S.ef x ∈ S.Ω n)
    (hgauge : (i.1 : ℕ) < n → ∀ q : (stepGrid S hn).Idx, (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q) →
      ∃ v A, GaugeOn G S (gset S n (octant q)) n m.tA U v A)
    (hcurrent : (i.1 : ℕ) < n → ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ x →
      sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ m.tJ) :
    FinerTerm hG U Q.βd m i (R.pairSet i.2) (R.onPairs i.2) (ϱ * Real.exp (-κ * i.size)) where
  isConn := Cubes.mem_domains.1 hX
  one_le := h1
  reads := fun _ _ h2 h3 => (hR.onPairs_congr hX hR.sites_subset h2 h3).2
  interior := hint
  holo := hR.fieldFam hX h hcont
  triv := fun hlt => ⟨_, hw hlt, hR.trivTerm hX hR.sites_subset hcont h.complexified h.L_le h.M_le h.valid h0 hc
    ((Nat.succ_le_of_lt hlt).trans hn) h𝓡 ((Nat.succ_le_of_lt hlt).trans hk') h.zero h.anti⟩
  inv := fun _ hq _ _ hr _ hu h2 h3 => hR.onPairs_gauge hX hR.sites_subset hq hr hu h2 h3
  gauge := hgauge
  current := hcurrent

end Finer

end CoreLean.WilsonLoop

end
