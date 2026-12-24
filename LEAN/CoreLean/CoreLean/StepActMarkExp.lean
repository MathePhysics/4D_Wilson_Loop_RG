/-
`lem:fluctuation-identity`(iv) and `lem:marked-expansion` of BALABAN_CORE.tex at the step.

* `FluctData.vac`: the same data without marked factors, with values in `ℂ`; `actH_vac`: `𝖧_∅(Z)` of the data is the number
  `𝖧_∅(Z)` of these;
* `FluctData.mfam`: the sets `𝔐` of pairwise compatible marked polymers whose sets `𝔊(M)` form a partition of `𝔊`;
* `polyΛ`: the polymers of `π_{n+1}` which meet `Λ`; `ActStep.vacH`: their activities `𝖧_∅`;
* `marked_polymer_sum` (`eq:marked-polymer-sum`): `𝖨 = Σ_𝔐Ξ(𝔐)∏_M𝖧_{𝔊(M)}(M)`, `Ξ(𝔐)` the sum over the sets of pairwise compatible
  polymers compatible with every member of `𝔐`;
* `polymer_sum` (`eq:fluctuation-polymers`): `𝖨_∅ = Ξ(∅)`;
* `marked_expansion_step` (`eq:marked-expansion`): `𝖨/𝖨_∅ = Σ_𝔐Q(𝔐)∏_Me^{-Ψ(M)}𝖧_{𝔊(M)}(M)`.
-/
module

public import CoreLean.ClusterMarked
public import CoreLean.StepActIdent
public import CoreLean.StepActLinked

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology Interval

noncomputable section

namespace CoreLean

/-! ### Two auxiliary facts -/

namespace PolymerGrid

variable {N : ℕ} [NeZero N]

/-- The polymer sum over a type `Q` as a sum over finite sets of the values of an injective function on `Q`. -/
lemma Xi_image {Q C : Type*} {iQ : Fintype Q} [Fintype C] {f : Q → C} (hinj : Function.Injective f) (R : C → C → Prop)
    (H : C → ℂ) : Cluster.Xi (fun a b => R (f a) (f b)) Finset.univ (fun a => H (f a)) =
      ∑ T ∈ (Finset.univ : Finset (Finset C)).filter (fun T => (∀ c ∈ T, ∃ a, f a = c) ∧ ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → ¬ R c c'),
        ∏ c ∈ T, H c := by
  unfold Cluster.Xi
  refine Finset.sum_bij' (fun T _ => T.image f) (fun T _ => T.preimage f hinj.injOn) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
    · obtain ⟨a, -, h⟩ := Finset.mem_image.1 hc
      exact ⟨a, h⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hc'
      exact (Finset.mem_filter.1 hT).2 a ha a' ha' fun h => hne (by rw [h])
  · intro T hT
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun a _ => Finset.mem_univ a, fun a ha a' ha' hne => ?_⟩
    exact (Finset.mem_filter.1 hT).2.2 _ (Finset.mem_preimage.1 ha) _ (Finset.mem_preimage.1 ha') fun h => hne (hinj h)
  · intro T _
    ext a
    rw [Finset.mem_preimage, Finset.mem_image]
    exact ⟨fun ⟨a', ha', h⟩ => hinj h ▸ ha', fun h => ⟨a, h, rfl⟩⟩
  · intro T hT
    ext c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_preimage.1 ha
    · intro hc
      obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hT).2.1 c hc
      exact ⟨a, Finset.mem_preimage.2 hc, rfl⟩
  · intro T _
    rw [Finset.prod_image fun a _ b _ h => hinj h]

lemma filter_iff {α : Type*} {p q : α → Prop} {ip : DecidablePred p} {iq : DecidablePred q} (s : Finset α) (h : ∀ a, p a ↔ q a) :
    @Finset.filter α p ip s = @Finset.filter α q iq s := by
  have e : p = q := funext fun a => propext (h a)
  subst e; congr!

/-- `Ξ(𝔐)` as a sum over finite sets of sets of cubes. -/
lemma Xim_eq (P : Finset (Finset (Cube N))) (H : Finset (Cube N) → ℂ) (𝔐 : Finset (Finset (Cube N))) :
    Xim P (fun Z => H Z.1) 𝔐 = ∑ 𝒵 ∈ (Finset.univ : Finset (Finset (Finset (Cube N)))).filter (fun 𝒵 =>
      (∀ Z ∈ 𝒵, Z ∈ P ∧ ∀ M ∈ 𝔐, ¬ NotSim Z M) ∧ ∀ Z ∈ 𝒵, ∀ Z' ∈ 𝒵, Z ≠ Z' → ¬ NotSim Z Z'), ∏ Z ∈ 𝒵, H Z := by
  have hinj : Function.Injective fun Z : {Z : P // Pm P 𝔐 Z} => Z.1.1 := Subtype.val_injective.comp Subtype.val_injective
  refine (Xi_image hinj NotSim H).trans (Finset.sum_congr (filter_iff _ fun 𝒵 => ?_) fun _ _ => rfl)
  refine and_congr_left fun _ => forall_congr' fun Z => forall_congr' fun _ => ?_
  exact ⟨fun ⟨z, h⟩ => h ▸ ⟨z.1.2, z.2⟩, fun h => ⟨⟨⟨Z, h.1⟩, h.2⟩, rfl⟩⟩

end PolymerGrid

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']

/-- The term `f_σ` of a function composed with a linear map. -/
theorem term_clm (T : E →L[ℂ] E') (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R) {g : (ι → ℂ) → E}
    (hg : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g p) : term l σ (fun p => T (g p)) 0 = T (term l σ g 0) := by
  have hP : ∀ p ∈ Poly (fun _ : ι => (1 : ℝ)), ∀ i, ‖p i‖ < R := fun p hp i => (hp i).trans_lt hR
  obtain ⟨O, hOe⟩ : ∃ O : Set (ι → ℂ), O = Set.pi univ fun _ => Metric.ball (0 : ℂ) R := ⟨_, rfl⟩
  have hO : IsOpen O := by rw [hOe]; exact isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball
  have hmem : ∀ p : ι → ℂ, p ∈ O ↔ ∀ i, ‖p i‖ < R := fun p => by
    simp only [hOe, Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hD : ∀ (l : List ι) {g : (ι → ℂ) → E} {h : (ι → ℂ) → E'}, (∀ p ∈ O, AnalyticAt ℂ g p) → (∀ p ∈ O, h p = T (g p)) →
      ∀ p ∈ O, Dσ l σ h p = T (Dσ l σ g p) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih =>
      intro g h hg hh
      simp only [Dσ]
      split_ifs
      · refine ih (fun p hp => analyticAt_pd (hg p hp)) fun p hp => ?_
        unfold pd
        rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hp) hh)]
        have h1 := (T.hasFDerivAt.comp p (hg p hp).differentiableAt.hasFDerivAt).fderiv
        exact congrArg (fun B : (ι → ℂ) →L[ℂ] E' => B (Pi.single a 1)) h1
      · exact ih hg hh
  have hI : ∀ (l : List ι) {F : (ι → ℂ) → E}, ContinuousOn F (Poly fun _ => 1) → ∀ s ∈ Poly (fun _ : ι => (1 : ℝ)),
      iterInt l σ (fun p => T (F p)) s = T (iterInt l σ F s) := by
    intro l F hF
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih =>
      intro s hs
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Function.update s a (t : ℂ) ∈ Poly fun _ => 1 := fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        refine update_mem_poly hs ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
      simp only [iterInt]
      split_ifs
      · rw [intervalIntegral.integral_congr fun t ht => ih _ (hu t ht)]
        refine T.intervalIntegral_comp_comm (ContinuousOn.intervalIntegrable
          ((continuousOn_iterInt l σ (fun _ _ => le_rfl) hF).comp ?_ hu))
        exact (continuous_const.update a Complex.continuous_ofReal).continuousOn
      · exact ih _ (update_mem_poly hs (by rw [norm_zero]; exact zero_le_one))
  unfold term
  rw [iterInt_congr_on l σ (F₂ := fun q => T (Dσ l σ g q)) (fun q hq1 _ => hD l (fun p hp => hg p ((hmem p).1 hp)) (fun _ _ => rfl) q
    ((hmem q).2 fun i => (hq1 i).trans_lt hR)) 0 (fun i => by simp) fun i _ => rfl]
  exact hI l (fun p hp => (analyticAt_Dσ l σ (hg p (hP p hp))).continuousAt.continuousWithinAt) 0 fun i => by simp

end ParamExp

/-! ### The step -/

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  (A : ActStep hG rM F hj hmw hC γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **The data without marked factors**, with values in `ℂ`. -/
def FluctData.vac : FluctData G S n Λ Sb 𝓛 ℂ PEmpty.{1} κ E₀ εV t where
  χ := d.χ
  χ_meas := d.χ_meas
  χ_nonneg := d.χ_nonneg
  χ_le := d.χ_le
  χ_one := d.χ_one
  χ_zero := d.χ_zero
  V := d.V
  V_meas := d.V_meas
  V_holo := d.V_holo
  V_bd := d.V_bd
  D := PEmpty.elim
  D_ne := fun g => g.elim
  D_sub := fun g => g.elim
  X := fun g => g.elim
  X_meas := fun g => g.elim
  X_holo := fun g => g.elim
  Xs := PEmpty.elim
  X_bd := fun g => g.elim

/-- The polymers of `π_{n+1}` which meet `Λ`. -/
def polyΛ (Λ : Finset (scaleGrid S (n + 1)).Idx) : Finset (Finset (scaleGrid S (n + 1)).Idx) :=
  Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ MeetsC Λ Z

/-- **The activities `𝖧_∅`** of the polymers which meet `Λ`. -/
def ActStep.vacH (q : Quad (TT) N) (l : Pr) (Z : polyΛ (S := S) (n := n) Λ) : ℂ := A.actH d.vac ∅ Z.1 q l

/-- The sets of pairwise compatible marked polymers whose sets `𝔊(M)` form a partition of `𝔊`. -/
def FluctData.mfam (hj : n + 1 ≤ S.k) (𝔊 : Finset Gm) : Finset (Finset (Finset (scaleGrid S (n + 1)).Idx)) :=
  Finset.univ.filter fun 𝔐 => d.Fam hj 𝔊 𝔐 ∧ ∀ M ∈ 𝔐, (d.inn hj 𝔊 M).Nonempty

omit [NeZero N] in
lemma actTerm_vac (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) (B : Fd N S n) :
    d.actTerm ∅ l D (d.cutF ∅ D P) B = d.vac.actTerm ∅ l D (d.vac.cutF ∅ D P) B • (1 : 𝔸) := by
  have e : d.vac.actTerm ∅ l D (d.vac.cutF ∅ D P) B = d.cutF ∅ D P B • (d.mayer l D B • (1 : ℂ)) := rfl
  rw [e, smul_assoc, smul_assoc, one_smul]
  rfl

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  (hcond : ActCond F S cA CA κ εV t) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l : Pr} (hl : l ∈ 𝓛)

omit [NormOneClass 𝔸] [FiniteDimensional ℂ Pr] in
lemma fPair_vac (Z : Finset (scaleGrid S (n + 1)).Idx) (q : Quad (TT) N) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx))
    (P : Finset (Bd S n)) (s : (scaleGrid S (n + 1)).Idx → ℂ) :
    A.fPair d ∅ Z (d.cutF ∅) (fun _ _ _ => 0) q l D P s =
      A.fPair d.vac ∅ Z (d.vac.cutF ∅) (fun _ _ _ => 0) q l D P s • (1 : 𝔸) := by
  have e : A.fPair d.vac ∅ Z (d.vac.cutF ∅) (fun _ _ _ => 0) q l D P s =
      A.fI Sb (d.Z0 ∅ D P) (A.ext0 (d.Z0 ∅ D P) Z s) q 0 (d.vac.actTerm ∅ l D (d.vac.cutF ∅ D P)) := rfl
  have e' : A.fPair d ∅ Z (d.cutF ∅) (fun _ _ _ => 0) q l D P s =
      A.fI Sb (d.Z0 ∅ D P) (A.ext0 (d.Z0 ∅ D P) Z s) q 0 (d.actTerm ∅ l D (d.cutF ∅ D P)) := rfl
  rw [e, e']
  unfold ActStep.fI condI
  rw [← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  beta_reduce
  rw [smul_assoc, ← integral_smul_const]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
  beta_reduce
  rw [actTerm_vac, smul_assoc]

include hc hcond hU hSb h𝓛 hw hadm hl in
/-- `𝖧_∅(Z)` is a number. -/
theorem actH_vac (Z : Finset (scaleGrid S (n + 1)).Idx) :
    A.actH d ∅ Z (pt hG U (w l)) l = A.actH d.vac ∅ Z (pt hG U (w l)) l • (1 : 𝔸) := by
  have hκ1 := kap_ge hcond.κ10
  have e : A.actH d.vac ∅ Z (pt hG U (w l)) l = ∑ p ∈ d.pairs hj ∅ Z, (-1 : ℂ) ^ p.2.card •
      ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 ∅ p.1 p.2))
        (A.fPair d.vac ∅ Z (d.vac.cutF ∅) (fun _ _ _ => 0) (pt hG U (w l)) l p.1 p.2) 0 := rfl
  rw [e, Finset.sum_smul]
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (pairs_mem d).1 hp
  rw [smul_assoc]
  refine congrArg _ ?_
  have h1 := (fPair_holo A d.vac hc hcond hU hSb h𝓛 hw hadm hl (𝔊' := ∅) (D := p.1) (P := p.2) hp'.1 hp'.2.2.2.1).1
  have h2 := ParamExp.term_clm ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : 𝔸)) Finset.univ.toList
    (Z \ coarseSet S hj (d.Z0 ∅ p.1 p.2)) (R := Real.exp (4 * κ + 1)) (Real.one_lt_exp_iff.2 (by linarith only [hκ1])) h1
  refine Eq.trans (congrArg (fun f => ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 ∅ p.1 p.2)) f 0) ?_) h2
  exact funext fun s => fPair_vac A d Z _ l p.1 p.2 s

variable {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The members of a family without marked factors are compatible with every set which contains the sets of one. -/
lemma inn_eq_empty {𝔊 : Finset Gm} {𝔐 : Finset (Finset (scaleGrid S (n + 1)).Idx)} (h : d.Fam hj 𝔊 𝔐)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : ∀ M ∈ 𝔐, ¬ PolymerGrid.NotSim Z M) : d.inn hj 𝔊 Z = ∅ :=
  Finset.eq_empty_of_forall_notMem fun g hg => by
    obtain ⟨M, hM, h1⟩ := h.cov g (Finset.mem_filter.1 hg).1
    exact not_both (hZ M hM) (d.D_ne g) (Finset.mem_filter.1 hg).2 h1

include hc hcond hU hSb h𝓛 hw hadm hl in
/-- The sum of the activities of all sets, over the families of linked classes. -/
lemma sum_actH (𝔊 : Finset Gm) :
    (if 𝔊 = ∅ then 1 else 0) + ∑ Z, A.actH d 𝔊 Z (pt hG U (w l)) l =
      ∑ 𝒞 ∈ Finset.univ.filter fun 𝒞 => d.Fam hj 𝔊 𝒞, ∏ C ∈ 𝒞, A.actH d (d.inn hj 𝔊 C) C (pt hG U (w l)) l := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun 𝒞 => d.Fam hj 𝔊 𝒞) fun 𝒞 => 𝒞 = ∅]
  congr 1
  · have h0 : d.Fam hj 𝔊 ∅ ↔ 𝔊 = ∅ := by
      refine ⟨fun h => Finset.eq_empty_of_forall_notMem fun g hg => ?_, fun h => ⟨fun C hC => absurd hC (Finset.notMem_empty C),
        fun C hC => absurd hC (Finset.notMem_empty C), fun g hg => absurd (h ▸ hg) (Finset.notMem_empty g)⟩⟩
      obtain ⟨C, hC, -⟩ := h.cov g hg
      exact absurd hC (Finset.notMem_empty C)
    split_ifs with h
    · have e : ((Finset.univ.filter fun 𝒞 => d.Fam hj 𝔊 𝒞).filter fun 𝒞 => 𝒞 = ∅) = {∅} := by
        ext 𝒞
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h1 => h1.2, fun h1 => ⟨⟨Finset.mem_univ _, h1 ▸ h0.2 h⟩, h1⟩⟩
      rw [e, Finset.sum_singleton, Finset.prod_empty]
    · refine (Finset.sum_eq_zero fun 𝒞 h𝒞 => ?_).symm
      rw [Finset.mem_filter, Finset.mem_filter] at h𝒞
      exact absurd (h0.1 (h𝒞.2 ▸ h𝒞.1.2)) h
  · have e : ∑ Z, A.actH d 𝔊 Z (pt hG U (w l)) l = ∑ Z ∈ Finset.univ.filter fun Z : Finset (scaleGrid S (n + 1)).Idx =>
        (∀ g ∈ 𝔊, coarseSet S hj (d.D g) ⊆ Z) ∧ Z.Nonempty, A.actH d 𝔊 Z (pt hG U (w l)) l := by
      refine (Finset.sum_filter_of_ne fun Z _ hZ => ⟨?_, ?_⟩).symm
      · by_contra h
        push Not at h
        exact hZ (actH_zero_cover A d h _ _)
      · by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.1 h] at hZ
        exact hZ (actH_empty A d 𝔊 _ _)
    rw [e]
    refine Finset.sum_bij' (fun Z _ => d.classes hj 𝔊 Z) (fun 𝒞 _ => 𝒞.biUnion id) ?_ ?_ ?_ ?_ ?_
    · intro Z hZ
      obtain ⟨-, h1, a, ha⟩ := Finset.mem_filter.1 hZ
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, classes_fam h1⟩,
        Finset.nonempty_iff_ne_empty.1 ⟨_, Finset.mem_image_of_mem _ ha⟩⟩
    · intro 𝒞 h𝒞
      rw [Finset.mem_filter, Finset.mem_filter] at h𝒞
      obtain ⟨⟨-, h1⟩, h2⟩ := h𝒞
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun g hg => ?_, ?_⟩
      · obtain ⟨C, hC', h3⟩ := h1.cov g hg
        exact h3.trans fun c hc' => Finset.mem_biUnion.2 ⟨C, hC', hc'⟩
      · obtain ⟨C, hC'⟩ := Finset.nonempty_iff_ne_empty.2 h2
        obtain ⟨c, hc'⟩ := (h1.conn C hC').1
        exact ⟨c, Finset.mem_biUnion.2 ⟨C, hC', hc'⟩⟩
    · exact fun Z _ => classes_biUnion Z
    · intro 𝒞 h𝒞
      rw [Finset.mem_filter, Finset.mem_filter] at h𝒞
      exact Fam_classes h𝒞.1.2
    · intro Z hZ
      obtain ⟨-, h1, a, ha⟩ := Finset.mem_filter.1 hZ
      have h2 := classes_fam (d := d) (hj := hj) h1
      have h3 := actH_fam A d hc hcond hU hSb h𝓛 hw hadm hl (𝒞 := d.classes hj 𝔊 Z) ⟨_, Finset.mem_image_of_mem _ ha⟩
        (fun C hC' => (h2.conn C hC').1) h2.sep h2.cov
      rwa [classes_biUnion] at h3

include hc hcond hU hSb h𝓛 hw hadm hl hSΛ in
/-- **`eq:marked-polymer-sum`**, the sum over the polymers without marked factors being collected in `Ξ(𝔐)`. -/
theorem marked_polymer_sum (h : A.Bg Sb (pt hG U (w l)) σ) (𝔊 : Finset Gm) :
    A.bgInt d 𝔊 (pt hG U (w l)) σ l = ∑ 𝔐 ∈ d.mfam hj 𝔊,
      PolymerGrid.Xim (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) 𝔐 • ∏ M ∈ 𝔐, A.actH d (d.inn hj 𝔊 M) M (pt hG U (w l)) l := by
  rw [bgInt_eq A d hc hcond hU hSb h𝓛 hw hadm hl h 𝔊, sum_actH A d hc hcond hU hSb h𝓛 hw hadm hl 𝔊]
  obtain ⟨a, ha⟩ : ∃ a : Finset Gm → Finset (scaleGrid S (n + 1)).Idx → 𝔸, ∀ 𝔊' C, A.actH d 𝔊' C (pt hG U (w l)) l = a 𝔊' C :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Finset (scaleGrid S (n + 1)).Idx → ℂ, ∀ C, A.actH d.vac ∅ C (pt hG U (w l)) l = v C := ⟨_, fun _ => rfl⟩
  have hav : ∀ C, a ∅ C = v C • (1 : 𝔸) := fun C => by
    rw [← ha, ← hv]; exact actH_vac A d hc hcond hU hSb h𝓛 hw hadm hl C
  have ha0 : ∀ C, ¬ MeetsC Λ C → a ∅ C = 0 := fun C hC' => by rw [← ha]; exact actH_zero_meet A d hSΛ hC' _ _
  have hvH : A.vacH d (pt hG U (w l)) l = fun Z => v Z.1 := funext fun Z => hv Z.1
  simp only [ha]
  rw [hvH]
  clear hvH hv ha
  simp only [PolymerGrid.Xim_eq (polyΛ Λ) v, Finset.sum_smul]
  -- only the families whose polymers without marked factors meet `Λ` contribute
  rw [← Finset.sum_filter_of_ne (p := fun 𝒞 => ∀ C ∈ 𝒞, d.inn hj 𝔊 C = ∅ → MeetsC Λ C) fun 𝒞 _ hne => ?_]
  swap
  · by_contra hcon
    push Not at hcon
    obtain ⟨C, hC', h1, h2⟩ := hcon
    exact hne (Finset.prod_eq_zero hC' (by rw [h1]; exact ha0 C h2))
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun 𝒞 _ => ⟨𝒞.filter fun C => (d.inn hj 𝔊 C).Nonempty,
    𝒞.filter fun C => ¬ (d.inn hj 𝔊 C).Nonempty⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨𝔐, 𝒵⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp.1
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hp.2
    have h5 : ∀ Z ∈ 𝒵, (scaleGrid S (n + 1)).Conn Z ∧ MeetsC Λ Z := fun Z hZ => (Finset.mem_filter.1 (h3 Z hZ).1).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun C hC' => ?_, fun C hC' C' hC'' hne => ?_, fun g hg => ?_⟩⟩,
      fun C hC' h6 => ?_⟩
    · exact (Finset.mem_union.1 hC').elim (h1.conn C) fun h => LConn_of_conn (h5 C h).1
    · rcases Finset.mem_union.1 hC' with h6 | h6 <;> rcases Finset.mem_union.1 hC'' with h7 | h7
      · exact h1.sep C h6 C' h7 hne
      · exact fun h => (h3 C' h7).2 C h6 (PolymerGrid.notSim_symm h)
      · exact (h3 C h6).2 C' h7
      · exact h4 C h6 C' h7 hne
    · obtain ⟨M, hM, h6⟩ := h1.cov g hg
      exact ⟨M, Finset.mem_union_left _ hM, h6⟩
    · rcases Finset.mem_union.1 hC' with h7 | h7
      · exact absurd h6 (h2 C h7).ne_empty
      · exact (h5 C h7).2
  · intro 𝒞 h𝒞
    rw [Finset.mem_filter, Finset.mem_filter] at h𝒞
    obtain ⟨⟨-, h1⟩, h2⟩ := h𝒞
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun C hC' => h1.conn C (Finset.mem_filter.1 hC').1,
      fun C hC' C' hC'' => h1.sep C (Finset.mem_filter.1 hC').1 C' (Finset.mem_filter.1 hC'').1, fun g hg => ?_⟩,
      fun M hM => (Finset.mem_filter.1 hM).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun Z hZ => ?_, fun C hC' C' hC'' =>
      h1.sep C (Finset.mem_filter.1 hC').1 C' (Finset.mem_filter.1 hC'').1⟩⟩
    · obtain ⟨C, hC', h3⟩ := h1.cov g hg
      exact ⟨C, Finset.mem_filter.2 ⟨hC', g, Finset.mem_filter.2 ⟨hg, h3⟩⟩, h3⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hZ
      have h5 := Finset.not_nonempty_iff_eq_empty.1 h4
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Fam_conn h1 h3 h5, h2 Z h3 h5⟩, fun M hM => h1.sep Z h3 M (Finset.mem_filter.1 hM).1 ?_⟩
      rintro rfl
      exact h4 (Finset.mem_filter.1 hM).2
  · rintro ⟨𝔐, 𝒵⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp.1
    obtain ⟨-, h3, -⟩ := Finset.mem_filter.1 hp.2
    have h4 : ∀ Z ∈ 𝒵, ¬ (d.inn hj 𝔊 Z).Nonempty := fun Z hZ => by
      rw [inn_eq_empty d h1 (h3 Z hZ).2]; exact Finset.not_nonempty_empty
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · show (𝔐 ∪ 𝒵).filter _ = 𝔐
      rw [Finset.filter_union, Finset.filter_true_of_mem h2, Finset.filter_false_of_mem h4, Finset.union_empty]
    · show (𝔐 ∪ 𝒵).filter _ = 𝒵
      rw [Finset.filter_union, Finset.filter_false_of_mem fun M hM => not_not.2 (h2 M hM), Finset.filter_true_of_mem h4,
        Finset.empty_union]
  · exact fun 𝒞 _ => Finset.filter_union_filter_not_eq _ _
  · rintro ⟨𝔐, 𝒵⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp.1
    obtain ⟨-, h3, -⟩ := Finset.mem_filter.1 hp.2
    have h4 : ∀ Z ∈ 𝒵, d.inn hj 𝔊 Z = ∅ := fun Z hZ => inn_eq_empty d h1 (h3 Z hZ).2
    have h5 : Disjoint 𝔐 𝒵 := Finset.disjoint_left.2 fun M hM hZ => absurd (h4 M hZ) (h2 M hM).ne_empty
    show (∏ Z ∈ 𝒵, v Z) • ∏ M ∈ 𝔐, a (d.inn hj 𝔊 M) M = ∏ C ∈ 𝔐 ∪ 𝒵, a (d.inn hj 𝔊 C) C
    have h6 : ∏ Z ∈ 𝒵, a (d.inn hj 𝔊 Z) Z = algebraMap ℂ 𝔸 (∏ Z ∈ 𝒵, v Z) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun Z hZ => ?_
      rw [h4 Z hZ, hav Z, Algebra.algebraMap_eq_smul_one]
    rw [Finset.prod_union h5, h6, Algebra.smul_def, mul_comm]

include hc hcond hU hSb h𝓛 hw hadm hl hSΛ in
/-- **`eq:fluctuation-polymers`**: the integral without marked factors is `Ξ(∅)`. -/
theorem polymer_sum (h : A.Bg Sb (pt hG U (w l)) σ) :
    A.bgInt d.vac ∅ (pt hG U (w l)) σ l = PolymerGrid.Xim (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) ∅ := by
  have e : d.vac.mfam hj ∅ = {∅} := by
    ext 𝔐
    rw [Finset.mem_singleton]
    constructor
    · intro h1
      refine Finset.eq_empty_of_forall_notMem fun M hM => ?_
      obtain ⟨g, -⟩ := (Finset.mem_filter.1 h1).2.2 M hM
      exact g.elim
    · rintro rfl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun C hC' => absurd hC' (Finset.notMem_empty C),
        fun C hC' => absurd hC' (Finset.notMem_empty C), fun g => g.elim⟩, fun C hC' => absurd hC' (Finset.notMem_empty C)⟩
  have h1 := marked_polymer_sum A d.vac hc hcond hU hSb h𝓛 hw hadm hl hSΛ h ∅
  rw [e, Finset.sum_singleton, Finset.prod_empty, smul_eq_mul, mul_one] at h1
  exact h1

include hc hcond hU hSb h𝓛 hw hadm hl hSΛ in
/-- **`lem:marked-expansion`** at the step. -/
theorem marked_expansion_step (h : A.Bg Sb (pt hG U (w l)) σ) {κv : ℝ} (hκv : PolymerGrid.kappaVac ≤ κv)
    (hH : ∀ Z, (scaleGrid S (n + 1)).Conn Z → MeetsC Λ Z → ‖A.actH d.vac ∅ Z (pt hG U (w l)) l‖ ≤
      Real.exp (-5 * κv) * Real.exp (-κv * (scaleGrid S (n + 1)).d Z ∅)) (𝔊 : Finset Gm) :
    A.bgInt d.vac ∅ (pt hG U (w l)) σ l ≠ 0 ∧
      (∀ M, Summable fun k => ‖PolymerGrid.clTerm (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) (fun _ Z => ∃ i, PolymerGrid.NotSim (Z i).1 M) k‖) ∧
      (∀ T : Finset (Finset (scaleGrid S (n + 1)).Idx), T.Nonempty → Summable fun k =>
        ‖PolymerGrid.clTerm (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) (fun _ Z => ∀ M ∈ T, ∃ i, PolymerGrid.NotSim (Z i).1 M) k‖) ∧
      (A.bgInt d.vac ∅ (pt hG U (w l)) σ l)⁻¹ • A.bgInt d 𝔊 (pt hG U (w l)) σ l = ∑ 𝔐 ∈ d.mfam hj 𝔊,
        (PolymerGrid.Qm (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) 𝔐 *
          ∏ M ∈ 𝔐, Complex.exp (-PolymerGrid.Psi (polyΛ Λ) (A.vacH d (pt hG U (w l)) l) M)) •
            ∏ M ∈ 𝔐, A.actH d (d.inn hj 𝔊 M) M (pt hG U (w l)) l := by
  have hs : 0 < gridSide S (S.L ^ S.mM) (n + 1) := gridSide_pos S S.mM (n + 1)
  have hP : ∀ Z ∈ polyΛ (S := S) (n := n) Λ, PolymerGrid.IsConn Z := fun Z hZ => (Finset.mem_filter.1 hZ).2.1
  have hH' : ∀ Z : polyΛ (S := S) (n := n) Λ, ‖A.vacH d (pt hG U (w l)) l Z‖ ≤
      Real.exp (-5 * κv) * Real.exp (-κv * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun Z => by
    have h1 := (Finset.mem_filter.1 Z.2).2
    refine (hH Z.1 h1.1 h1.2).trans (le_of_eq ?_)
    exact congrArg (fun x => Real.exp (-5 * κv) * Real.exp (-κv * x))
      (d_empty_eq_size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n hs Z.1)
  have h1 := polymer_sum A d hc hcond hU hSb h𝓛 hw hadm hl hSΛ h
  have h2 := marked_polymer_sum A d hc hcond hU hSb h𝓛 hw hadm hl hSΛ h 𝔊
  obtain ⟨h3, h4, h5, -⟩ := PolymerGrid.marked_ratio hs (polyΛ Λ) hP hκv _ hH' ∅
  refine ⟨by rw [h1]; exact h3, h4, h5, ?_⟩
  rw [h1, h2]
  exact PolymerGrid.marked_expansion hs (polyΛ Λ) hP hκv _ hH' _ _

end WalkFamilies
end CoreLean

end
