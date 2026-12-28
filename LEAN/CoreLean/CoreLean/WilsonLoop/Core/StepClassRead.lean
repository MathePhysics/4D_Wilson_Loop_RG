module

public import CoreLean.WilsonLoop.Core.StepArgPairSpace
public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.ClassNearJoined
public import CoreLean.WilsonLoop.Core.CreatedOpen
public import CoreLean.WilsonLoop.Core.DomainChangeClasses
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.WilsonLoop.Core.ReadRegularAlong

@[expose] public section

/-!
# The arguments of a step in the open class of the second family

Core, the proof of `thm:step-density`: the terms of the second family are defined on an open class of pairs with a gauge field. A pair of the class has a representative in the space of
its scale, and the condition of the class holds for it. Near the pair of an argument of a step, every pair is the pair of an argument with the same gauge field and with nearby forms, so that
the bounds of a step give the representative and the set of the arguments gives the condition.

* `RepArgs.eventually_exists_coords`: the pairs near the pair of an argument are pairs of nearby arguments over its gauge field.
* `exists_eventually_mem_class`: near the pair of an argument of `stepOpen` all pairs lie in the class, over one gauge field.
* `exists_restrict_mem_innerPairs`: the restriction of the argument lies with a neighbourhood in the class, read on the lattice of the density over the reference sequence.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pairs near the pair of an argument are pairs of nearby arguments over its gauge field.** The exponential gives the form, and the third form of the second entry takes up its change. -/
theorem RepArgs.eventually_exists_coords (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) i} (hx : x.IsBase G)
    {X : Set (Tor (ellT S.L S.mT))} {z : RepCoords hG (SequenceAverages.N0 S) i} (hz : ∀ b : XBonds S X, ‖aC S • (z.1 b.val.1 b.val.2 : Mat)‖ ≤ 1 / 1024)
    {P : RepCoords hG (SequenceAverages.N0 S) i → Prop} (hP : ∀ᶠ z' in 𝓝 z, P z') :
    ∀ᶠ a in 𝓝 (pairCoords S ((x.ofCoords z).layerPair X)), ∀ q : RetainedSmallField.PairOn (N := N) S X, pairCoords S q = a → q ∈ PairManifold S G X →
      ∃ z', P z' ∧ (x.ofCoords z').layerPair X = q := by
  have hD : ∀ μ y, Ds2 (aC S) x.U x.K μ y + D0 (aC S) x.U x.ψ μ y ∈ G.lieC := fun μ y =>
    (G.lieCSubmodule hG).add_mem (WalkFamilies.Ds2_mem_lieC hG _ (fun μ y => hle (hx.U_mem μ y)) hx.K_mem _ _) (D0_mem_lieC hG _ (fun μ y => hle (hx.U_mem μ y)) hx.ψ_mem _ _)
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG, ∀ μ y, (d μ y : Mat) = Ds2 (aC S) x.U x.K μ y + D0 (aC S) x.U x.ψ μ y :=
    ⟨fun μ y => ⟨_, hD μ y⟩, fun _ _ => rfl⟩
  have hU : ∀ b, restrictSupport S (RetainedSmallField.fineSet S X) x.U b ∈ G.carrier := fun b => hx.U_mem _ _
  -- the pair of an argument in the coordinates of the pairs over the gauge field
  have hpair : ∀ z' : RepCoords hG (SequenceAverages.N0 S) i, (x.ofCoords z').layerPair X =
      PairTerms.mkPair hG S (restrictSupport S (RetainedSmallField.fineSet S X) x.U) (fun b => z'.1 b.val.1 b.val.2, fun b => d b.val.1 b.val.2 + z'.2.1 b.val.1 b.val.2) := fun z' =>
    Prod.ext (funext fun b => congrArg (fun M => expU M * x.U b.val.1 b.val.2) (mul_smul Complex.I (aC S) (z'.1 b.val.1 b.val.2 : Mat)).symm)
      (funext fun b => congrArg (· + (z'.2.1 b.val.1 b.val.2 : Mat)) (hd b.val.1 b.val.2).symm)
  obtain ⟨e, he, he0, hev⟩ := WalkFamilies.exists_coords_nhds (hG := hG) hGc hU (z₀ := (fun b => z.1 b.val.1 b.val.2, fun b => d b.val.1 b.val.2 + z.2.1 b.val.1 b.val.2)) hz (hpair z).symm
  obtain ⟨l, hl⟩ : ∃ l : PairTerms.PCX hG S X → RepCoords hG (SequenceAverages.N0 S) i, l = fun c =>
      (fun μ y => if h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ then c.1 ⟨(μ, y), h⟩ else z.1 μ y,
        fun μ y => if h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ then c.2 ⟨(μ, y), h⟩ - d μ y else z.2.1 μ y, z.2.2) := ⟨_, rfl⟩
  have hlc : Continuous l := by
    rw [hl]
    refine Continuous.prodMk (continuous_pi fun μ => continuous_pi fun y => ?_) (Continuous.prodMk (continuous_pi fun μ => continuous_pi fun y => ?_) continuous_const)
    · by_cases h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ
      · simp only [dite_eq_left h]; exact (continuous_apply _).comp continuous_fst
      · simp only [dite_eq_right h]; exact continuous_const
    · by_cases h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ
      · simp only [dite_eq_left h]; exact ((continuous_apply _).comp continuous_snd).sub continuous_const
      · simp only [dite_eq_right h]; exact continuous_const
  have hl0 : l (fun b => z.1 b.val.1 b.val.2, fun b => d b.val.1 b.val.2 + z.2.1 b.val.1 b.val.2) = z := by
    rw [hl]
    refine Prod.ext (funext fun μ => funext fun y => ?_) (Prod.ext (funext fun μ => funext fun y => ?_) rfl)
    · by_cases h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ
      · exact dite_eq_left h
      · exact dite_eq_right h
    · by_cases h : y ∈ bondsOf (RetainedSmallField.fineSet S X) μ
      · exact (dite_eq_left h).trans (add_sub_cancel_left _ _)
      · exact dite_eq_right h
  have hlp : ∀ c, (x.ofCoords (l c)).layerPair X = PairTerms.mkPair hG S (restrictSupport S (RetainedSmallField.fineSet S X) x.U) c := fun c => by
    rw [hpair]
    refine congrArg _ (Prod.ext (funext fun b => ?_) (funext fun b => ?_))
    · rw [hl]; exact dite_eq_left b.property
    · rw [hl]; exact (congrArg (d b.val.1 b.val.2 + ·) (dite_eq_left b.property)).trans (add_sub_cancel _ _)
  have ht : Tendsto (fun a => l (e a)) (𝓝 (pairCoords S ((x.ofCoords z).layerPair X))) (𝓝 z) := by
    have h1 := hlc.continuousAt.tendsto.comp he.tendsto
    rw [he0, hl0] at h1
    exact h1
  filter_upwards [hev, ht.eventually hP] with a h1 h2 q hq hm
  exact ⟨l (e a), h2, (hlp _).trans (h1 q hq hm)⟩

/-- **Near the pair of an argument of a step all pairs lie in the class of the second family, over one gauge field.** The class is given by a condition `𝒪`, which holds at the arguments, and
by a representative over the gauge field in the space of the scale `j`; `q` is a pair on `X` which is that of the representatives, up to the second entry outside the interior bonds. -/
theorem exists_eventually_mem_class (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L)
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
      ∀ {j : ℕ}, j ≤ S.k → (∀ i, j < i → S.Ω i = ∅) → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S → ∀ {X Yt Ys : Set (Tor (ellT S.L S.mT))}, X ⊆ S.Ω j →
        extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) ⊆ Yt → X ⊆ Ys → ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 1024 →
      ∀ {α₀ α₁ γ₀' : ℝ}, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' →
      ∀ {𝒪 : RealPairSets S N}, IsPairClass G 𝒪 → ∀ {i : ℕ} {B : ℝ} {Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin i → ℝ} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)},
        𝒟 ⊆ RepArgs.classRead G 𝒪 X → ∀ {Y W : Finset (Site (SequenceAverages.N0 S))} {s : BdArgs N (SequenceAverages.N0 S) i Y},
        s ∈ stepOpen hG S W Yt Ys Q.βd t n' γ₀ B Bo δ 𝒟 → ∀ q : RetainedSmallField.PairOn (N := N) S X, (∀ b, q.2 b ∈ G.lieC) →
        (∀ x : RepArgs N (SequenceAverages.N0 S) i, x.Represents G (aC S) W s → q.1 = (x.layerPair X).1 ∧
          ∀ b : XBonds S X, IsInteriorBond S (RetainedSmallField.fineSet S X) b.val.1 b.val.2 → q.2 b = (x.layerPair X).2 b) →
        ∃ x : RepArgs N (SequenceAverages.N0 S) i, x.IsBase G ∧ q ∈ PairManifold S G X ∧ ∀ᶠ a in 𝓝 (pairCoords S q), ∀ q' : RetainedSmallField.PairOn (N := N) S X, pairCoords S q' = a → q' ∈ PairManifold S G X →
          (q', restrictSupport S (RetainedSmallField.fineSet S X) x.U) ∈ 𝒪 X ∧ ∃ A', PairSpaceRep Q j X α₀ α₁ γ₀' q' (restrictSupport S (RetainedSmallField.fineSet S X) x.U) A' := by
  obtain ⟨c₅, cdl, Crm, h1, h2, h3, hmem⟩ := exists_stepArg_pairSpace (hG := hG) hGc hconn hR₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, h1, h2, h3, ?_⟩
  intro S Q hL hsame hϱ h27 hmc hM hm₁ hRM j hjk hemp hN X Yt Ys hXj hYt hYs t n' γ₀ ht hn' hγ₀ n1 n2 n3 n4 α₀ α₁ γ₀' a1 a2 a3 𝒪 h𝒪 i B Bo δ 𝒟 h𝒟 Y W s hs q hqJ hq
  obtain ⟨-, x, hx, x₀, O, z, hOo, hb, hO, hz, -, rfl⟩ := hs
  have hle : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨e1, e2⟩ := hq _ hx
  have hl : ∀ z' : RepCoords hG (SequenceAverages.N0 S) i, (x₀.ofCoords z').LieForms G := fun z' => RepArgs.lieForms_ofCoords (T := S) z'
  have hb' : ∀ z' : RepCoords hG (SequenceAverages.N0 S) i, (x₀.ofCoords z').IsBase G := fun z' => RepArgs.IsBase.ofCoords (T := S) hb z'
  have hm₁' : (x₀.ofCoords z).layerPair X ∈ PairManifold S G X := RepArgs.layerPair_mem_pairManifold hle (hb' z) (hl z) X hG
  have hsmall : ∀ b : XBonds S X, ‖aC S • (z.1 b.val.1 b.val.2 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 / 1024 := fun b => by
    have k := ((hO z hz).1.vector b.val.2 (hYs b.property.1)).1
    rw [RetainedSmallField.norm_aC_smul]
    exact ((mul_le_mul (a0_le_spacing b.val.2) (norm_le_pi_norm (fun μ => (x₀.ofCoords z).A μ b.val.2) b.val.1) (norm_nonneg _) ((a0_pos S).le.trans (a0_le_spacing b.val.2))).trans k).trans n4
  have hev := RepArgs.eventually_exists_coords hGc hle hb hsmall (hOo.mem_nhds hz)
  refine ⟨x₀, hb, fun b => ⟨e1 ▸ (hm₁' b).1, hqJ b⟩, ?_⟩
  -- the second entry of the nearby pairs, corrected outside the interior bonds
  have hT : Tendsto (fun a : PairCoords (N := N) S X => ((a.1, a.2 + (((x₀.ofCoords z).layerPair X).2 - q.2)) : PairCoords (N := N) S X)) (𝓝 (pairCoords S q)) (𝓝 (pairCoords S ((x₀.ofCoords z).layerPair X))) := by
    have c : Continuous fun a : PairCoords (N := N) S X => ((a.1, a.2 + (((x₀.ofCoords z).layerPair X).2 - q.2)) : PairCoords (N := N) S X) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have c0 := c.tendsto (pairCoords S q)
    have e : (((pairCoords S q).1, (pairCoords S q).2 + (((x₀.ofCoords z).layerPair X).2 - q.2)) : PairCoords (N := N) S X) = pairCoords S ((x₀.ofCoords z).layerPair X) :=
      Prod.ext (funext fun b => congrArg (fun U => (U b : Matrix (Fin N) (Fin N) ℂ)) e1) (add_sub_cancel _ _)
    exact e ▸ c0
  filter_upwards [hT.eventually hev] with a ha q' hq' hm'
  subst hq'
  obtain ⟨z', hz', hp⟩ := ha (q'.1, q'.2 + (((x₀.ofCoords z).layerPair X).2 - q.2)) rfl fun b =>
    ⟨(hm' b).1, (G.lieCSubmodule hG).add_mem (hm' b).2 ((G.lieCSubmodule hG).sub_mem (hm₁' b).2 (hqJ b))⟩
  have hi : ∀ b : XBonds S X, IsInteriorBond S (RetainedSmallField.fineSet S X) b.val.1 b.val.2 → q'.2 b = ((x₀.ofCoords z').layerPair X).2 b := fun b hb => by
    rw [hp]
    exact ((congrArg (q'.2 b + ·) (sub_eq_zero.2 (e2 b hb).symm)).trans (add_zero _)).symm
  have h1' : q'.1 = ((x₀.ofCoords z').layerPair X).1 := by rw [hp]
  obtain ⟨k1, -, k3⟩ := hO z' hz'
  have k4 : x₀.ofCoords z' ∈ 𝒟 := by
    have := k3.self_of_nhds
    rwa [RepArgs.ofCoords_coords (hl z').1 (hl z').2 fun l μ y => (z'.2.2.2 l μ y).2] at this
  refine ⟨h𝒪.interior X _ _ (h𝒟 k4 (hb' z') (hl z')) q' h1' hi, restrictForm S X (x₀.ofCoords z').A, ?_⟩
  exact hmem S Q hL hsame hϱ h27 hmc hM hm₁ hRM hjk hemp hN hXj hYt hYs ht hn' hγ₀ n1 n2 n3 (n4.trans (by norm_num)) k1 hb.U_mem (hl z').1 hb.K_mem hb.ψ_mem (hl z').2 hb.skew q'
    (fun b => (congrFun h1' b).trans (congrArg (fun M => expU M * x₀.U b.val.1 b.val.2) (mul_smul Complex.I (aC S) (z'.1 b.val.1 b.val.2 : Matrix (Fin N) (Fin N) ℂ)).symm))
    (fun b => (hm' b).2) hi α₀ α₁ γ₀' a1 a2 a3

omit [NeZero N] in
/-- A property of the pairs near a pair on a set of the torus holds for the pairs near it on the lattice of the density. -/
theorem PairOn.eventually_of_pairCoords {n : ℕ} [NeZero n] {h : n = SequenceAverages.N0 S} {X : Finset (Site n)} {X' : Set (Tor (ellT S.L S.mT))}
    (hX : RetainedSmallField.fineSet S X' = Site.cast h '' (X : Set (Site n))) {q : PairOn N X} {R : RetainedSmallField.PairOn (N := N) S X' → Prop}
    (hq : ∀ᶠ a in 𝓝 (pairCoords S (pairOnEquiv hX q)), ∀ q', pairCoords S q' = a → q' ∈ PairManifold S G X' → R q') :
    ∀ᶠ a in 𝓝 q.toAmbient, ∀ q' : PairOn N X, q'.toAmbient = a → q'.MemComplexified G → R (pairOnEquiv hX q') := by
  have hco : ∀ p : PairOn N X, (pairCoordsEquivAmbient hX).symm p.toAmbient = pairCoords S (pairOnEquiv hX p) := fun p => by
    rw [ContinuousLinearEquiv.symm_apply_eq, pairCoordsEquivAmbient_pairCoords, Equiv.symm_apply_apply]
  have h1 : Tendsto (pairCoordsEquivAmbient (N := N) hX).symm (𝓝 q.toAmbient) (𝓝 (pairCoords S (pairOnEquiv hX q))) := by
    rw [← hco]; exact (pairCoordsEquivAmbient (N := N) hX).symm.continuous.tendsto _
  refine (h1.eventually hq).mono fun a ha q' hq' hc => ha _ (by rw [← hq', hco]) ?_
  rw [mem_pairManifold_iff hX, Equiv.symm_apply_apply]
  exact hc

/-- **The restriction of an argument of a step to a domain of the last layer lies with a neighbourhood in the class of the second family**, read on the lattice of the density. The step has the
sequence of domains `D`, and the class is that of the reference sequence `D₀`. -/
theorem exists_restrict_mem_innerPairs (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L)
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm cα : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < cα ∧
      ∀ {C : CubeSystem} {he : C.eM ≤ C.mT} {Rr R : ℕ} [NeZero Rr] [NeZero R] (D₀ : DomainSeq C.toScales C.eM he Rr) (D : DomainSeq C.toScales C.eM he R) (Q : PairSetting hG D₀.toSeqDom),
      C.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 27 ≤ D.toSeqDom.R → 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM → m₁ ≤ C.eM → C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM →
      ∀ {j : ℕ} (hj : j ≤ C.k), (∀ l, j < l → D.toSeqDom.Ω l = ∅) → 4 * (C.L ^ j + 2) < SequenceAverages.N0 D.toSeqDom →
      ∀ {F : Finset (C.pi j hj).Idx} {Y : Finset (Site C.size)} (hXY : (C.pi j hj).unionSites F ⊆ Y) {Y' W : Finset (Site (SequenceAverages.N0 D.toSeqDom))} (hY : Y' = Y.image (Site.cast D.size_eq_N0))
        {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}, C.toTorus ((C.pi j hj).unionSites F) ⊆ D.toSeqDom.Ω j → ((C.pi j hj).unionSites F).image (Site.cast D.size_eq_N0) ⊆ W →
        extSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites F)) ((R₁ * D.toSeqDom.L ^ m₁ : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) ⊆ Yt → C.toTorus ((C.pi j hj).unionSites F) ⊆ Ys →
      ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ → 20 * (C.L : ℝ) ^ 4 * (C.L : ℝ) ^ C.eM * t ≤ c₅ → (C.L : ℝ) ^ C.eM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 1024 →
      ∀ {α₀ α₁ γ₀' : ℝ}, 0 ≤ α₀ → 0 < α₁ → Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' → (C.L : ℝ) ^ 2 * α₀ ≤ cα → (C.L : ℝ) * α₁ ≤ cα →
      ∀ {𝒪 𝔒 : RealPairSets D₀.toSeqDom N}, IsPairClass G 𝒪 →
        (∀ p ∈ 𝒪 (C.toTorus ((C.pi j hj).unionSites F)), (∃ A', PairSpaceRep Q j (C.toTorus ((C.pi j hj).unionSites F)) α₀ α₁ γ₀' p.1 p.2 A') → p ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites F))) →
      ∀ {i : ℕ} {B : ℝ} {Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {δ : Fin i → ℝ} {𝒟 : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) i)},
        𝒟 ⊆ RepArgs.classRead (S := D.toSeqDom) G 𝒪 (C.toTorus ((C.pi j hj).unionSites F)) →
        ∀ {s : BdArgs N C.size i Y}, BdArgs.cast D.size_eq_N0 hY s ∈ stepOpen hG D.toSeqDom W Yt Ys Q.βd t n' γ₀ B Bo δ 𝒟 → s.1.restrict hXY ∈ innerPairs G (torusOver D₀ hj 𝔒) F := by
  obtain ⟨c₅, cdl, Crm, h1, h2, h3, K⟩ := exists_eventually_mem_class (hG := hG) hGc hconn hR₀ hP₀ hSize hBox
  obtain ⟨cα, h4, HA⟩ := exists_agreeAt G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₅, cdl, Crm, cα, h1, h2, h3, h4, ?_⟩
  intro C he Rr R _ _ D₀ D Q hL hsame hϱ h27 hM hm₁ hRM j hj hemp hN F Y hXY Y' W hY Yt Ys hXj hXW hYt hYs t n' γ₀ ht hn' hγ₀ n1 n2 n3 n4 α₀ α₁ γ₀' p0 p1 a1 a2 a3 a4 a5 𝒪 𝔒 h𝒪 h𝔒
    i B Bo δ 𝒟 h𝒟 s hs
  have hX := D.ef_preimage_toTorus ((C.pi j hj).unionSites F)
  have hXW' : ∀ y ∈ RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites F)), y ∈ Y' ∩ W := fun y hy => by
    have hy' : y ∈ ((C.pi j hj).unionSites F).image (Site.cast D.size_eq_N0) := by
      rw [← Finset.mem_coe, Finset.coe_image]
      exact hX ▸ hy
    exact Finset.mem_inter.2 ⟨hY ▸ Finset.image_subset_image hXY hy', hXW hy'⟩
  have h𝒪' : IsPairClass (S := D.toSeqDom) G 𝒪 := ⟨h𝒪.nhds, h𝒪.gauge, h𝒪.interior⟩
  obtain ⟨x, hxb, hqm, hev⟩ := K D.toSeqDom (PairSetting.changeDomains (S := D₀.toSeqDom) D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top D.toSeqDom.cubes D.toSeqDom.sep Q)
    hL hsame hϱ h27 ((Nat.le_add_right _ 2).trans Q.mc_add_two_le) hM hm₁ hRM hj hemp hN hXj hYt hYs ht hn' hγ₀ n1 n2 n3 n4 a1 a2 a3 h𝒪' h𝒟 hs (pairOnEquiv hX (s.1.restrict hXY))
    (fun b => hs.1 ⟨b.val, bondsIn_mono Finset.inter_subset_left (mem_bondsIn.2 ⟨hXW' _ b.2.1, hXW' _ b.2.2⟩)⟩)
    fun x hx => ⟨funext fun b => (hx.pair_fst hXY hX hXW' b).trans (congrArg (fun M => expU M * x.U b.val.1 b.val.2) (mul_smul Complex.I (aC D.toSeqDom) (x.A b.val.1 b.val.2))),
      fun b hb => hx.pair_snd hXY hX hXW' b hb⟩
  -- the class at a pair near the restriction, read on the lattice
  have key : ∀ q' : PairOn N ((C.pi j hj).unionSites F), ((pairOnEquiv hX q', restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites F))) x.U) ∈
        𝒪 (C.toTorus ((C.pi j hj).unionSites F)) ∧ ∃ A', PairSpaceRep (PairSetting.changeDomains (S := D₀.toSeqDom) D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top
          D.toSeqDom.cubes D.toSeqDom.sep Q) j (C.toTorus ((C.pi j hj).unionSites F)) α₀ α₁ γ₀' (pairOnEquiv hX q') (restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom
          (C.toTorus ((C.pi j hj).unionSites F))) x.U) A') → (q', fun (μ : Fin 4) (y : Site C.size) => x.U μ (y.cast D.size_eq_N0)) ∈ torusOver D₀ hj 𝔒 F := fun q' ⟨k1, A', k2⟩ => by
    have k3 := h𝔒 _ k1 ⟨A', (HA D₀.toSeqDom Q hL hsame hϱ hM _ _ _ _ _ _ _ _ hj a4 a5 p0 p1 le_rfl le_rfl _ _ _ _).2 k2⟩
    have k4 := (mem_torusOver_iff (D := D₀) (hj := hj) (𝔒 := 𝔒) rfl (D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F)) (V := fun (μ : Fin 4) (y : Site C.size) => x.U μ (y.cast D.size_eq_N0)) (fun _ => rfl)).2 k3
    exact Set.mem_of_eq_of_mem (congrArg (fun p => (p, fun (μ : Fin 4) (y : Site C.size) => x.U μ (y.cast D.size_eq_N0))) (Equiv.symm_apply_apply (pairOnEquiv hX) q').symm) k4
  refine ⟨fun (μ : Fin 4) (y : Site C.size) => x.U μ (y.cast D.size_eq_N0), key _ (hev.self_of_nhds _ rfl hqm), ?_⟩
  exact (PairOn.eventually_of_pairCoords hX hev).mono fun a ha q' hq' hc => key _ (ha q' hq' hc)

end CoreLean.WilsonLoop

end
