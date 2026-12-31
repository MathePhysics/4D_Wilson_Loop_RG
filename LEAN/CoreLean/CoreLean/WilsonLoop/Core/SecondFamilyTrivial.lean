module

public import CoreLean.NearRep
public import CoreLean.WilsonLoop.Core.DerivedFamily
public import CoreLean.WilsonLoop.Core.JoinedDefined
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# The terms of the second family near the trivial pair

Core (`BALABAN_CORE.tex`), `lem:trivial-coordinates`(i), `def:derived-terms`, and `prop:lower-scale-chain`, "The second family": the pairs of the quintuples `P` with `𝒩_X(P) < 1`, over the
gauge field `1`, are pairs of the class `𝔓_j(X)` of the terms of the second family.  Such a pair is joined to real pairs within `𝔈_j(X; θρ)` (`joined_quint`), and so it is a root of the third
form; it is a representative of `𝔘^c_j(X; α₀, α₁)` over the trivial field, since the radii `ρ` are small against `α₀`, `α₁` (`regular_membership`).

* `exists_quint_mem_derivedOver`: the pairs near the trivial pair are pairs of the class.
* `DomainSeq.pairAt`: a pair on the lattice of the sequence of domains, read on a set of sites of the lattice of the density.
* `RegularFamily.IsRegularAlong.trivTerm`: **the properties of a term of the second family at the pairs near the trivial pair**, the hypothesis of `prop:finer-second-order`.
-/

@[expose] public section

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- The second entry of the pair of a quintuple takes values in `𝔤^c`, its configuration in `G^c`. -/
theorem quint_mem {S : SeqDom} (hComplex : G.carrier ≤ G.complexified) (P : QCoord hG S) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    P.toQuint.cfg (aC S) μ x ∈ G.complexified ∧ P.toQuint.second (aC S) hG μ x ∈ G.lieC := by
  have hE : ∀ i, evQ hG S i P ∈ G.lieC := fun i => (P i).2
  have hKm : ∀ μ ν x, prK hG S P μ ν x ∈ G.lieC := fun μ ν x =>
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hE _) (hE _))
  have hbase : ∀ μ x, P.toQuint.base (aC S) μ x ∈ G.complexified := expMul_mem (aC S) hG (fun _ _ => G.complexified.one_mem) fun _ _ => hE _
  have hcfg : ∀ μ x, P.toQuint.cfg (aC S) μ x ∈ G.complexified := expMul_mem (aC S) hG hbase fun _ _ => hE _
  exact ⟨hcfg μ x, (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (hE _)
    (Ds2_mem (aC S) hG (fun _ _ => G.complexified.one_mem) hKm μ x)) (current_mem_lieC (aC S) hG hcfg μ x))
    (current_mem_lieC (aC S) hG hbase μ x)) (PairTerms.D0_mem_at hG (aC S) hbase (hE _) (hE _))⟩

/-- **The pairs near the trivial pair are pairs of the class of the second family** (Core, `lem:trivial-coordinates`(i), `def:derived-terms`): the pair of a quintuple `P` with `𝒩_X(P) < 1`, with
the gauge field `1`, lies in `𝔓_j(X)`, if the radii of the scale `j` are small. -/
theorem exists_quint_mem_derivedOver (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L)
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ cdl Crm : ℝ, 0 < cdl ∧ 0 < Crm ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → 1 ≤ S.mM →
      ∀ {ρ : StepRadii}, ρ.IsValid N S.L → (∀ i, 0 < ρ.ρ₀ i) → 0 < ρ.c → ∀ {j : ℕ}, j + 1 ≤ S.k → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S → 0 < ρ.ρ₁ j →
      ∀ {r₀ r₁ c α₀ α₁ : ℝ}, (∀ i ≤ j, ρ.ρ₀ i ≤ r₀) → (∀ i ≤ j, ρ.ρ₁ i ≤ r₁) → (S.L : ℝ) ^ S.mM * (2 * ρ.ρ₁ j) ≤ cdl → ρ.ρ₁ j ≤ 1 / 512 →
      Crm * (2 * ρ.ρ₁ j) ≤ α₀ → ρ.ρ₁ j ≤ α₁ → ρ.ρ₀ j / ρ.CJ ≤ α₀ → ∀ {𝓡 𝓡₀ : Set (Root S N)} {k' : ℕ}, trivialRoot S N k' ∈ 𝓡 → j + 1 ≤ k' →
      ∀ {X : Set (Tor (ellT S.L S.mT))}, X ⊆ S.Ω j → ∀ {P : QCoord hG S}, semZ hG S X j Q.βd (ρ.trivWeights S.L j) P < 1 →
        (restrictPair S X (P.toQuint.cfg (aC S)) (P.toQuint.second (aC S) hG), restrictSupport S (RetainedSmallField.fineSet S X) 1) ∈
          derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ := regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨cdl, Crm, hcdl, hCrm, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hM hm₁ hRM hmM ρ hρ h0 hc j hj hN hρ₁ r₀ r₁ c α₀ α₁ hr₀ hr₁ n2 n4 a1 a2 a3 𝓡 𝓡₀ k' h𝓡 hk' X hX P hP
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  have hL : 28 ≤ S.L := hSL ▸ hR₀
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hd1 : ρ.factor .large j j ≤ 1 := (hρ.factor_mem .large le_rfl).2
  have hCJ : 0 ≤ ρ.CJ := zero_le_one.trans hρ.one_le_CJ
  obtain ⟨F, hF⟩ := joined_quint (Q := Q) (Ω := fun _ => Set.univ) hcx hL hmM hρ h0 hc hj h𝓡 hk' rfl (fun _ _ => subset_rfl) hP
  have hsep : (⟨j, fun _ => Set.univ, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩ : PairData S N).IsSeparated := ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩
  have hint : (⟨j, fun _ => Set.univ, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩ : PairData S N).IsInterior := fun _ _ _ _ => mem_univ _
  replace hF := hF.large hρ hsep
  -- the pair is a root of the third form
  have hdeep : JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X p} (⟨j, fun _ => Set.univ, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩, F) := by
    refine hF.restrict (j := j) (Ω := fun _ => Set.univ) (X := X) subset_rfl fun p' hp' e1 e2 e3 e4 => ?_
    obtain ⟨⟨j', Ω', X', Ub', J', U'⟩, F'⟩ := p'
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    obtain ⟨⟨r, tw, R, hin, hBf⟩, hE⟩ := hp'
    have key : ∀ {t t' : ℕ → ℝ}, (∀ i ≤ j', t i ≤ t' i) → LayerLe (S := S) (fun _ => Set.univ) (fun _ => Set.univ) j' j' X' t t' := fun {t t'} ht x _ l m hl hm => by
      obtain rfl := (inLayer_le le_rfl (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) hm hl)
      exact ⟨le_rfl, fun k _ T _ hT => hT.trans (ht l hl.le)⟩
    have hf : ∀ i ≤ j', 0 ≤ ρ.factor .large j' i := fun i hi => by linarith only [(hρ.factor_mem .large hi).1]
    have k₀ : ∀ i ≤ j', ρ.factor .large j' i * ρ.ρ₀ i ≤ ρ.factor .large j' i * r₀ := fun i hi => mul_le_mul_of_nonneg_left (hr₀ i hi) (hf i hi)
    exact
      { formed := ⟨r, tw, _, .third hin ⟨le_rfl, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, subset_rfl⟩,
          hBf.form.restrict (by linarith only [Q.βd_pos]) rfl subset_rfl (key fun i hi => mul_le_mul_of_nonneg_left (hr₁ i hi) (hf i hi)), hBf.regular.below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl fun _ _ => le_rfl⟩
        gauges := layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun _ => mul_nonneg zero_le_one ((h0 0).le.trans (hr₀ 0 (Nat.zero_le _)))
        forms := hE.restrict Q.βd_pos.le rfl subset_rfl (key k₀) (key fun i hi => mul_le_mul_of_nonneg_left (hr₁ i hi) (hf i hi)) (key fun i hi =>
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hr₀ i hi) hCJ) (hf i hi))
        interior := fun _ _ _ _ => mem_univ _
        separated := ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩
        scale := rfl
        set := rfl }
  refine ⟨_, F, hdeep, rfl, fun _ _ => rfl, rfl, restrictForm S X F.A, ?_⟩
  -- the representative
  obtain ⟨-, hE⟩ := hF.mem
  obtain ⟨t, ht, t1, t2, t3⟩ : ∃ t : ℝ, 0 < t ∧ 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ ∧ t ≤ ρ.ρ₁ j ∧ Real.sqrt N * t ≤ 1 / 512 := by
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    refine ⟨min (ρ.ρ₁ j) (min (c₅ / (20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM)) (1 / 512 / Real.sqrt N)), lt_min hρ₁ (lt_min (by positivity) (by positivity)), ?_, min_le_left _ _, ?_⟩
    · exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' hN0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hUv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) → (1 : Config N (SequenceAverages.N0 S)) μ x =
      supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) 1) μ x := fun μ x hx =>
    (configValue_on S (restrictSupport S (RetainedSmallField.fineSet S X) 1) hx).symm
  have hAv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) → formValue S X (restrictForm S X F.A) μ x = F.A μ x := fun μ x hx =>
    formValue_on S (restrictForm S X F.A) hx
  refine (hreg S Q hSL hSame hϱ h27 hmc hM hm₁ hRM ((Nat.le_succ j).trans hj) X hX (γ₀ := α₀) ht hρ₁ t1
    ((mul_le_mul_of_nonneg_left (by linarith only [t2]) (by positivity)).trans n2) t3 n4
    (restrictPair S X (P.toQuint.cfg (aC S)) (P.toQuint.second (aC S) hG)) (restrictSupport S (RetainedSmallField.fineSet S X) 1) (restrictForm S X F.A) 1
    (fun _ _ _ _ => G.carrier.one_mem) (fun l _ => ⟨fun μ ν x _ => plaq_one_le S μ ν x ht.le l, fun μ x _ _ _ => ?_⟩)
    (fun _ => rfl) (fun b => hE.form_mem b.val.1 b.val.2 b.2) ?_ ?_ (fun b => (quint_mem hcx P _ _).2) ?_ fun b => hE.rep b.val.1 b.val.2 b.2).2 α₀ α₁ α₀
    ((mul_le_mul_of_nonneg_left (by linarith only [t2]) hCrm.le).trans a1) a2 le_rfl
  · rw [current_one, Pi.zero_apply, Pi.zero_apply, norm_zero]
    exact div_nonneg ht.le (pow_pos (Lattices.sp_pos S.Lpos l) 3).le
  · refine (le_div_iff₀' hs).1 ((supOn_le_iff (div_nonneg hρ₁.le hs.le)).2 fun q hq => (le_div_iff₀' hs).2 ?_)
    rw [hAv q.1 q.2 hq]
    exact (hE.form_sup _ q.2 (hint.inLayer hq.1) q.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1)
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff (div_nonneg hρ₁.le (pow_pos hs 2).le)).2 fun q hq => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    have e : Transports.gradU (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) 1))
        (formValue S X (restrictForm S X F.A)) (q.1, q.2.1) q.2.2 = Transports.gradU (aC S) (1 : Config N (SequenceAverages.N0 S)) F.A (q.1, q.2.1) q.2.2 := by
      show Dfw _ _ q.1 (formValue S X (restrictForm S X F.A) q.2.1) q.2.2 = Dfw _ (1 : Config N (SequenceAverages.N0 S)) q.1 (F.A q.2.1) q.2.2
      unfold Dfw
      rw [← hUv q.1 q.2.2 ⟨hq.1, hq.2.1⟩, hAv q.2.1 q.2.2 ⟨hq.1, hq.2.2.1⟩, hAv q.2.1 _ ⟨hq.2.1, hq.2.2.2⟩]
    exact (mul_le_mul_of_nonneg_left (congrArg norm e).le (pow_pos hs 2).le).trans
      ((hE.form_grad _ q.2.2 (hint.inLayer hq.1) q.1 q.2.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1))
  · have hα : 0 ≤ α₀ := (div_nonneg (h0 j).le hCJ).trans a3
    exact ⟨hα, _, _, _, ExplicitConditions.divergenceForms (hG := hG) (P := ⟨j, fun _ => Set.univ, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩) hN hint hE hα
      ((mul_le_of_le_one_left (div_nonneg (h0 j).le hCJ) hd1).trans a3) hUv fun μ x hx => formValue_on S (restrictPair S X (P.toQuint.cfg (aC S)) (P.toQuint.second (aC S) hG)).2 hx.1⟩

/-- The pair of a quintuple is analytic in the quintuple. -/
theorem quint_analyticAt {S : SeqDom} (P : QCoord hG S) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun P : QCoord hG S => ((P.toQuint.cfg (aC S) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) P ∧
      AnalyticAt ℂ (fun P : QCoord hG S => P.toQuint.second (aC S) hG μ x) P := by
  have hl : ∀ i, AnalyticAt ℂ (fun P : QCoord hG S => evQ hG S i P) P := fun i =>
    (LinearMap.toContinuousLinearMap (evQ hG S i)).analyticAt P
  have hKa : ∀ μ ν x, AnalyticAt ℂ (fun P : QCoord hG S => prK hG S P μ ν x) P := fun μ ν x =>
    ((hl (Sum.inr (Sum.inr (Sum.inl (μ, ν, x))))).sub (hl (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))))).fun_const_smul (c := (1 / 2 : ℂ))
  have hb : ∀ μ x, AnalyticAt ℂ (fun P : QCoord hG S => ((P.toQuint.base (aC S) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) P := fun μ x =>
    analyticAt_expMul (hl _) analyticAt_const
  have hc : ∀ μ x, AnalyticAt ℂ (fun P : QCoord hG S => ((P.toQuint.cfg (aC S) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) P := fun μ x =>
    analyticAt_expMul (hl _) (hb μ x)
  have hJ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hc) μ) x
  have hJ' := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hb) μ) x
  exact ⟨hc μ x, ((((hl _).add (analyticAt_Ds2 (fun _ _ => analyticAt_const) hKa μ x)).add hJ).sub hJ').add (analyticAt_D0 (hb μ x) fun _ => hl _)⟩

/-- **The norm of a quintuple grows with the set**: its numbers are taken over the bonds, the plaquettes, and the pairs of sites of the set. -/
theorem semZ_mono_set {S : SeqDom} {X Y : Set (Tor (ellT S.L S.mT))} (h : X ⊆ Y) {j : ℕ} {β : ℝ} {w : QWeights} (P : QCoord hG S) :
    semZ hG S X j β w P ≤ semZ hG S Y j β w P := by
  have hs : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S Y := preimage_mono h
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := semZ_le_iff.1 (le_refl (semZ hG S Y j β w P))
  have hB : ∀ {a : ℝ} {B : Form1 N (SequenceAverages.N0 S)}, Lip1 S Y j a B → Lip1 S X j a B := fun h1 =>
    ⟨fun ν x hx => h1.1 ν x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hx => h1.2 μ ν x (RetainedSmallField.plaqIn_mono S hs hx)⟩
  refine semZ_le_iff.2 ⟨⟨(mul_le_mul_of_nonneg_left ?_ w.w₁.2).trans a1, (mul_le_mul_of_nonneg_left ?_ w.w₁.2).trans a2⟩,
    (mul_le_mul_of_nonneg_left ?_ w.w₂.2).trans a3, (mul_le_mul_of_nonneg_left ?_ w.w₃.2).trans a4, (mul_le_mul_of_nonneg_left ?_ w.w₄.2).trans a5⟩
  · refine (sem1_le_iff (apply_nonneg _ _)).2 ?_
    obtain ⟨b1, b2, b3⟩ := (sem1_le_iff (apply_nonneg (sem1 S Y j β) (prA hG S P))).1 le_rfl
    exact ⟨fun ν x hx => b1 ν x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hx => b2 μ ν x (RetainedSmallField.plaqIn_mono S hs hx), fun μ ν x x' hb => b3 μ ν x x' (hb.trans h)⟩
  · refine (sem0_le_iff (apply_nonneg _ _)).2 ?_
    obtain ⟨b1, b3⟩ := (sem0_le_iff (apply_nonneg (sem0 S Y j β) (prψ hG S P))).1 le_rfl
    exact ⟨fun x hx => b1 x (hs hx), fun x x' hb => b3 x x' (hb.trans h)⟩
  · exact (semB_le_iff (apply_nonneg _ _)).2 (hB ((semB_le_iff (apply_nonneg (semB S Y j) (prB hG S P))).1 le_rfl))
  · exact (semP_le_iff (apply_nonneg _ _)).2 fun μ x hx => (semP_le_iff (apply_nonneg (semP S Y j) (prp hG S P))).1 le_rfl μ x (WalkFamilies.isInteriorBond_mono hs hx)
  · refine (sem2_le_iff (apply_nonneg _ _)).2 ?_
    obtain ⟨b1, b3⟩ := (sem2_le_iff (apply_nonneg (sem2 S Y j β) (prK hG S P))).1 le_rfl
    exact ⟨fun μ ν x hμ hx => b1 μ ν x hμ (RetainedSmallField.plaqIn_mono S hs hx), fun μ ν hμ x x' hb => b3 μ ν hμ x x' (hb.trans h)⟩

section Link

variable {C : CubeSystem} {R : ℕ} [NeZero R]

/-- **A pair on the lattice of the sequence of domains, read on a set of sites of the lattice of the density.** -/
def DomainSeq.pairAt (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (X : Finset (Site C.size))
    (q : Config N (SequenceAverages.N0 D.toSeqDom) × Form1 N (SequenceAverages.N0 D.toSeqDom)) : PairOn N X :=
  (pairOnEquiv (D.ef_preimage_toTorus X)).symm (restrictPair D.toSeqDom (C.toTorus X) q.1 q.2)

/-- The pair of a configuration and its current is read as the pair of the configuration on the lattice of the density. -/
theorem DomainSeq.pairAt_current (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (X : Finset (Site C.size)) (U : Config N C.size) :
    D.pairAt X (U.cast D.size_eq_N0, current (aC D.toSeqDom) hG (U.cast D.size_eq_N0)) = PairOn.ofCurrent (aC D.toSeqDom) hG X U :=
  pairOnEquiv_symm_currentPair (D := D) hG (D.ef_preimage_toTorus X) U

omit [NeZero N] in
/-- The trivial pair is read as the trivial pair. -/
theorem DomainSeq.pairAt_trivial (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (X : Finset (Site C.size)) :
    D.pairAt X ((1 : Config N _), (0 : Form1 N _)) = PairOn.trivial := rfl

omit [NeZero N] in
/-- A pair lies in a class with a gauge field on the lattice of the density if its restriction lies in the class on the torus with the restriction of the gauge field. -/
theorem DomainSeq.pairAt_mem_torusOver_iff {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {j : ℕ} {hj : j ≤ C.k}
    {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom X) N)}
    {X : Finset (C.pi j hj).Idx} {q : Config N (SequenceAverages.N0 D.toSeqDom) × Form1 N (SequenceAverages.N0 D.toSeqDom)} {V : Config N C.size} :
    (D.pairAt ((C.pi j hj).unionSites X) q, V) ∈ torusOver D hj 𝔒 X ↔
      (restrictPair D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X)) q.1 q.2, torusConfig D hj X V) ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites X)) := by
  show (pairOnEquiv _ ((pairOnEquiv _).symm _), _) ∈ 𝔒 _ ↔ _
  rw [Equiv.apply_symm_apply]

/-- **The properties of a term of the second family at the pairs near the trivial pair**, the hypothesis of `prop:finer-second-order`.  The class contains the pairs of the quintuples `P` with
`𝒩(P) < 1` over the gauge field `1` (`exists_quint_mem_derivedOver`), and it is closed under the gauge transformations with values in `G`. -/
theorem RegularFamily.IsRegularAlong.trivTerm {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {j : ℕ} {hj : j ≤ C.k} {c : CubeGrid C.size} {E : RegularFamily N (C.pi j hj) c}
    {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom X) N)}
    {E₀ κ : ℝ} (hE : E.IsRegularAlong G (torusOver D hj 𝔒) E₀ κ) (hComplex : G.carrier ≤ G.complexified) {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : c.Idx} (hz : z ∈ c.pointsIn ((C.pi j hj).unionSites X)) {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hY : C.toTorus ((C.pi j hj).unionSites X) ⊆ Y) {β : ℝ} {w : QWeights}
    (h1 : ∀ P : QCoord hG D.toSeqDom, semZ hG D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X)) j β w P < 1 →
      (restrictPair D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X)) (P.toQuint.cfg (aC D.toSeqDom)) (P.toQuint.second (aC D.toSeqDom) hG),
        restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X))) 1) ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites X)))
    (h2 : ∀ p ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites X)), ∀ v : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, v x ∈ G.carrier) →
      (gaugePair D.toSeqDom v p.1, supportGauge p.2 v) ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites X))) :
    TrivTerm hG Y j β w {q | D.pairAt ((C.pi j hj).unionSites X) q ∈ overPairs (torusOver D hj 𝔒) X} (fun q => E X (D.pairAt ((C.pi j hj).unionSites X) q) z)
      (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) := by
  have hT := D.ef_preimage_toTorus ((C.pi j hj).unionSites X)
  have hYs : RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X)) ⊆ RetainedSmallField.fineSet D.toSeqDom Y := preimage_mono hY
  have hone : ∀ P : QCoord hG D.toSeqDom, semZ hG D.toSeqDom Y j β w P < 1 →
      (D.pairAt ((C.pi j hj).unionSites X) (P.toQuint.cfg (aC D.toSeqDom), P.toQuint.second (aC D.toSeqDom) hG), (1 : Config N C.size)) ∈ torusOver D hj 𝔒 X := fun P hP =>
    DomainSeq.pairAt_mem_torusOver_iff.2 (h1 P ((semZ_mono_set (S := D.toSeqDom) (j := j) (β := β) (w := w) hY P).trans_lt hP))
  refine ⟨fun P hP => ⟨1, hone P hP⟩, fun P hP => ?_, fun P hP => hE.norm_le X hX z hz _ ⟨1, hone P hP⟩, fun q hq q' hq' hr u hu hU hJ => ?_⟩
  · refine HolomorphicAlongFamilies.analyticAt_comp (hE.holomorphicAlong X hX z hz 1)
      (ψ := fun P : QCoord hG D.toSeqDom => D.pairAt ((C.pi j hj).unionSites X) (P.toQuint.cfg (aC D.toSeqDom), P.toQuint.second (aC D.toSeqDom) hG)) ?_ ?_
    · refine Eventually.of_forall fun P' => AnalyticAt.differentiableAt ?_
      exact AnalyticAt.prod (AnalyticAt.pi fun b => (quint_analyticAt P' _ _).1) (AnalyticAt.pi fun b => (quint_analyticAt P' _ _).2)
    · have h4 := ((semZ hG D.toSeqDom Y j β w).continuous_of_finiteDimensional.tendsto P).eventually (gt_mem_nhds hP)
      exact h4.mono fun P' h => ⟨hone P' h, fun b => quint_mem hComplex P' _ _⟩
  · obtain ⟨V, hV⟩ := hq
    have hV' := DomainSeq.pairAt_mem_torusOver_iff.1 hV
    obtain ⟨W, hW⟩ := exists_config_of_supported hT (supportGauge (torusConfig D hj X V) u)
    have e := pairOnEquiv_symm_gaugePair hT u (restrictPair D.toSeqDom (C.toTorus ((C.pi j hj).unionSites X)) q.1 q.2)
    have h4 : (D.pairAt ((C.pi j hj).unionSites X) q).gauge (fun x => u (x.cast D.size_eq_N0)) ∈ overPairs (torusOver D hj 𝔒) X :=
      ⟨W, e ▸ (mem_torusOver_iff rfl hT hW).2 (h2 _ hV' u hu)⟩
    have h5 : (D.pairAt ((C.pi j hj).unionSites X) q').EqInner ((D.pairAt ((C.pi j hj).unionSites X) q).gauge fun x => u (x.cast D.size_eq_N0)) := by
      refine ⟨funext fun b => ?_, fun b hb => ?_⟩
      · have hb := (bondsInEquivOfEq hT b).2
        have h6 := hU b.1.1 (b.1.2.cast D.size_eq_N0) ⟨hYs hb.1, hYs hb.2⟩
        rw [PairOn.gauge_U, Site.cast_add_unit]
        exact h6
      · exact hJ b.1.1 (b.1.2.cast D.size_eq_N0) (WalkFamilies.isInteriorBond_mono hYs ((isInteriorBond_fineSet_cast_iff hT).2 hb))
    exact (hE.interior_local X hX z hz _ hq' _ h4 h5).trans
      (hE.gauge_invariant X hX z hz _ ⟨V, hV⟩ (fun _ => ⟨hr.cfg _ _, hr.second _ _⟩) _ (fun _ => hu _) h4)

end Link

end CoreLean.WilsonLoop

end
