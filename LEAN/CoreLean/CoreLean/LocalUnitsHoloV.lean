module

public import CoreLean.LocalUnitsHolo

@[expose] public section

/-! # `lem:local-units`(iii): the holomorphy of `𝒱_□` in the gauge field

* `qs_cut`: `Q^*ρ(x, μ)` reads `ρ` at the layer bonds whose box contains `(x, μ)` (`qseqStar_zero_of`);
* `constraintOp_coord_analyticAt`: the coordinate `(Q^*𝖺QA)(x, μ)` is analytic where `Q` is analytic at the layer
  bonds whose box contains `(x, μ)` (`QseqStar_analyticAt` for the data restricted to these bonds);
* `Asop_coord_analyticAt`: the coordinate `(Δ(𝐔) + D_𝐔D^*_𝐔 + Q^*𝖺Q)A(x, μ)` is analytic. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "QQ" => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat))
local notation "QS" => SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat))

/-- **`Q^*ρ(x, μ)` reads `ρ` at the layer bonds whose box contains `(x, μ)`.** -/
lemma qs_cut (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (V : Config N (SequenceAverages.N0 S)) (ρ ρ' : SequenceIndex.LBond S → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (h : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 → ρ c = ρ' c) :
    QS V ρ μ x = QS V ρ' μ x := by
  have h0 := qseqStar_zero_of hnn V (ρ - ρ') μ x (fun c hc => by rw [Pi.sub_apply, h c hc, sub_self])
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

open Classical in
/-- The restriction of data on the layer bonds to a set `B` of them. -/
def restrictLB (B : Set (SequenceIndex.LBond S)) :
    (SequenceIndex.LBond S → Mat) →ₗ[ℂ] (SequenceIndex.LBond S → Mat) where
  toFun ν c := if c ∈ B then ν c else 0
  map_add' ν ν' := by
    funext c
    by_cases hc : c ∈ B <;> simp [hc]
  map_smul' z ν := by
    funext c
    by_cases hc : c ∈ B <;> simp [hc]

omit [NeZero N] in
lemma restrictLB_mem {B : Set (SequenceIndex.LBond S)} (ν : SequenceIndex.LBond S → Mat) {c : SequenceIndex.LBond S}
    (hc : c ∈ B) : restrictLB B ν c = ν c := if_pos hc

omit [NeZero N] in
lemma restrictLB_not_mem {B : Set (SequenceIndex.LBond S)} (ν : SequenceIndex.LBond S → Mat)
    {c : SequenceIndex.LBond S} (hc : c ∉ B) : restrictLB B ν c = 0 := if_neg hc

/-- The layer bonds whose box contains the bond `(x, μ)`. -/
def boxesThrough (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : Set (SequenceIndex.LBond S) :=
  {c | (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2}

/-- **`(Q^*𝖺QA)(x, μ)` through the data at the boxes through `(x, μ)`.** -/
lemma constraintOp_eq_cut (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (V : Config N (SequenceAverages.N0 S)) (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) V aa A μ x =
      QS V (restrictLB (boxesThrough μ x) (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ V A c)) μ x := by
  show QS V (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) (QQ V A)) μ x = _
  refine qs_cut hnn V _ _ μ x fun c hc => ?_
  rw [restrictLB_mem _ (show c ∈ boxesThrough μ x from hc)]
  rfl

open Classical in
omit [NeZero N] in
lemma restrictLB_idem (B : Set (SequenceIndex.LBond S)) (ν : SequenceIndex.LBond S → Mat) :
    restrictLB B (restrictLB B ν) = restrictLB B ν := by
  funext c
  by_cases hc : c ∈ B
  · rw [restrictLB_mem _ hc, restrictLB_mem _ hc]
  · rw [restrictLB_not_mem _ hc, restrictLB_not_mem _ hc]

/-- **The data `w·Q(U_p)A` restricted to a set `B` of layer bonds are analytic** where `Q` is analytic at `B`. -/
lemma restricted_data_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E} (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S))
    (B : Set (SequenceIndex.LBond S))
    (hQ : ∀ c ∈ B, ∀ A' : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) A' c) p₀) :
    AnalyticAt ℂ (fun p => restrictLB B (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (Uf p) A c)) p₀ := by
  refine analyticAt_pi_iff.2 fun c => ?_
  by_cases hc : c ∈ B
  · have e : (fun p => restrictLB B (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (Uf p) A c) c) =
        fun p => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (Uf p) A c := funext fun p => restrictLB_mem _ hc
    rw [e]
    exact (hQ c hc A).fun_const_smul
  · have e : (fun p => restrictLB B (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (Uf p) A c) c) =
        fun _ => 0 := funext fun p => restrictLB_not_mem _ hc
    rw [e]
    exact analyticAt_const

/-- **`Q^*(U_p)` applied to analytic data supported in `B` is analytic** where `Q` is analytic at `B`. -/
lemma qs_restrict_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E} (B : Set (SequenceIndex.LBond S))
    (hQ : ∀ c ∈ B, ∀ A' : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) A' c) p₀)
    {ν : E → SequenceIndex.LBond S → Mat} (hν : AnalyticAt ℂ ν p₀) :
    AnalyticAt ℂ (fun p => QS (Uf p) (restrictLB B (ν p))) p₀ := by
  have hCLM : AnalyticAt ℂ (fun p => LinearMap.toContinuousLinearMap (QS (Uf p) ∘ₗ restrictLB B)) p₀ := by
    refine WalkLocal.triple_linear_family_analyticAt fun ρ => ?_
    exact QseqStar_analyticAt Uf (restrictLB B ρ) (fun c hc A' => by
      have hb : c ∈ B := by
        by_contra hb
        exact hc (restrictLB_not_mem _ hb)
      exact hQ c hb A')
  have h := SFAnalytic.clm_apply_analyticAt hCLM hν
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]

/-- **The coordinate `(Q^*𝖺QA)(x, μ)` is analytic** where `Q` is analytic at the layer bonds whose box contains
`(x, μ)`. -/
theorem constraintOp_coord_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E} (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      ∀ B : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) B c) p₀) :
    AnalyticAt ℂ (fun p => SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (Uf p) aa A μ x)
      p₀ := by
  have hν := restricted_data_analyticAt Uf aa A (boxesThrough μ x) hQ
  have hall := qs_restrict_analyticAt Uf (boxesThrough μ x) hQ hν
  have hcoord : AnalyticAt ℂ (fun p => QS (Uf p) (restrictLB (boxesThrough μ x)
      (restrictLB (boxesThrough μ x) (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (Uf p) A c))) μ x) p₀ :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hall μ) x
  refine hcoord.congr (Filter.Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [restrictLB_idem]
  exact (constraintOp_eq_cut hnn (Uf p) aa A μ x).symm

/-- **The coordinate `(Δ(𝐔) + D_𝐔D^*_𝐔 + Q^*𝖺Q)A(x, μ)` is analytic** in the links where `Q` is analytic at the layer
bonds whose box contains `(x, μ)`. -/
theorem Asop_coord_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => (Uf p μ z : Mat)) p₀) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      ∀ B : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) B c) p₀) :
    AnalyticAt ℂ (fun p => WalkLocal.Asop S hG (Uf p) A μ x) p₀ := by
  have h1 := SFAnalytic.hessOp_analyticAt_of_links hG (PairConcrete.aC S) hU A μ x
  have hDs : ∀ z, AnalyticAt ℂ (fun p => Ds1L (PairConcrete.aC S) (Uf p) A z) p₀ := fun z => by
    show AnalyticAt ℂ (fun p => ∑ ν, Dbw (PairConcrete.aC S) (Uf p) ν (A ν) z) p₀
    exact Finset.analyticAt_fun_sum _ fun ν _ =>
      SFBounds.Dbw_analyticAt_of_links (f := fun _ => A ν) _ hU (fun _ => analyticAt_const) ν z
  have h2 : AnalyticAt ℂ (fun p => D0L (PairConcrete.aC S) (Uf p) (Ds1L (PairConcrete.aC S) (Uf p) A) μ x) p₀ :=
    SFBounds.Dfw_analyticAt_of_links (f := fun p => Ds1L (PairConcrete.aC S) (Uf p) A) _ hU hDs μ x
  have h3 := constraintOp_coord_analyticAt hnn Uf ((1 : ℝ) : ℂ) A μ x hQ
  exact (h1.add h2).add h3

end WalkFamilies
end CoreLean

end
