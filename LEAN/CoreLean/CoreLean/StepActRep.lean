/-
`thm:fluctuation-integral` of BALABAN_CORE.tex, "the pairs of the space": the quadruple of a representative.

* `tilde_gset_sub`: `Y^∼ ⊆ Z'` for the smallest union `Z'` of cubes of `π_{n+1}` which contains the cubes near `Y`;
* `mix_eq`: the quadruples `q_t` of `lem:space-admissible` in the coordinates of the activities;
* `FluctStep.repW`: the coordinates of the quadruple of a representative `(U, A', K, ψ, p)` of a pair of
  `𝔘^c_{n+1}(Z; α'₀, α'₁)`, with `K`, `ψ` restricted to `Z`;
* `FluctStep.pt_repW`, `FluctStep.adm_repW`: the quadruple, and `q_t` is admissible for `|t| ≤ C_A M⁴`;
* `FluctStep.samePair_rep`: two representatives of one pair give the same pair on `Z^-`.
-/
module

public import CoreLean.LARepMove
public import CoreLean.LADivRestrict
public import CoreLean.LARestrForms
public import CoreLean.LAGeom1
public import CoreLean.GaussOrth
public import CoreLean.StepActPairCongr
public import CoreLean.StepFluct

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace Contracted.Grid

open Lattices

variable {g : Grid} {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

/-- A cube which has a point in common with a cube of `Y` lies in the smallest coarse union which contains `Y^{∼2}`. -/
lemma cube_sub_prime {Y : Finset g.Idx} {c c' : g.Idx} (hc : c ∈ Y) (hcc : (g.cube c ∩ g.cube c').Nonempty) :
    g.cube c' ⊆ (coarse g h n' hn).cubes (prime hn (tilde (tilde Y))) := by
  have ht : Touch c c' := by
    by_contra hcon
    obtain ⟨x, h1, h2⟩ := hcc
    have h3 := far_of_not_touch hcon h1 h2
    rw [dist_self] at h3
    exact absurd g.ha (not_lt.2 h3)
  refine (cube_subset_coarse (hn := hn) c').trans (subset_biUnion_of_mem (u := fun C => (coarse g h n' hn).cube C) ?_)
  exact K_mem_prime (subset_tilde _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, ht⟩))

/-- The same on a torus with any description of its period. -/
lemma cube_sub_prime' (g : Grid) {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') {p : ℝ} (hp : g.s * g.N = p)
    {Y : Finset g.Idx} {c c' : g.Idx} (hc : c ∈ Y)
    (hcc : (cell g.a (fun ν => ((g.a * ((c ν).val : ℝ) : ℝ) : AddCircle p)) ∩
      cell g.a (fun ν => ((g.a * ((c' ν).val : ℝ) : ℝ) : AddCircle p))).Nonempty) :
    cell g.a (fun ν => ((g.a * ((c' ν).val : ℝ) : ℝ) : AddCircle p)) ⊆
      ⋃ C ∈ prime hn (tilde (tilde Y)), cell (((2 * h + 1 : ℕ) : ℝ) * g.a)
        (fun ν => ((((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ) : ℝ) : AddCircle p)) := by
  subst hp
  exact cube_sub_prime (hn := hn) hc hcc

end Contracted.Grid

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **`Y^∼ ⊆ Z'`** for the smallest union `Z'` of cubes of `π_{j+1}` which contains the cubes near `Y`. -/
theorem tilde_gset_sub {S : SeqDom} {j : ℕ} (hj : j + 1 ≤ S.k) (Y : Finset (scaleGrid S j).Idx) :
    RetainedSmallField.tilde S (gridSide S (S.L ^ S.mM) j) (gset S j Y) ⊆ gset S (j + 1) (coarseSet S hj Y) := by
  have key : ∀ c ∈ Y, ∀ c', (cell (gridSide S (S.L ^ S.mM) j) (gctr S j c) ∩
      cell (gridSide S (S.L ^ S.mM) j) (gctr S j c')).Nonempty →
      cell (gridSide S (S.L ^ S.mM) j) (gctr S j c') ⊆ gset S (j + 1) (coarseSet S hj Y) := fun c hc c' h => by
    have h1 := cube_sub_prime' (scaleGrid S j) (scaleCells_succ S hj) (scaleGrid_period S (by omega)) hc h
    refine h1.trans (le_of_eq ?_)
    unfold gset gctr
    rw [gridSide_succ]
    rfl
  rintro x (hx | hx)
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact key c hc c ⟨x, hxc, hxc⟩ hxc
  · obtain ⟨c', ⟨hc', c, ⟨hcL, hcY⟩, ht⟩, hxc⟩ := mem_iUnion₂.1 hx
    obtain ⟨C, rfl⟩ := exists_gctr S (by omega) hcL
    obtain ⟨C', rfl⟩ := exists_gctr S (by omega) hc'
    have hCY : C ∈ Y := by
      have h1 : gset S j {C} ⊆ gset S j Y := by
        refine iUnion₂_subset fun D hD => ?_
        rw [Finset.mem_singleton.1 hD]
        exact hcY
      exact (gset_subset_iff (by omega)).1 h1 (Finset.mem_singleton_self C)
    exact key C hCY C' ht hxc

/-- A union of cubes of `π_j` is one in the sense of `prop:localised-action`. -/
lemma isCubeUnion_gset {S : SeqDom} {j : ℕ} (hj : j ≤ S.k) (Z : Finset (scaleGrid S j).Idx) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) j) (gset S j Z) :=
  ⟨gctr S j '' ↑Z, by rintro _ ⟨C, -, rfl⟩; exact gctr_lat S hj C, by
    unfold gset RetainedSmallField.cubesOf
    rw [biUnion_image]
    rfl⟩

section Mix

variable {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom}

/-- **The quadruple `q_t`** of `lem:space-admissible` is the one of the coordinates `w_t`. -/
theorem mix_eq (U : Config N (SequenceAverages.N0 T)) {v : Form1 N (SequenceAverages.N0 T) ×
    Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)}
    (hv : LieCQuad G v) (t : ℂ) :
    pt hG U (mixW hG t (projQC hG v)) = Quad.mix U v.1 v.2.1 v.2.2.1 v.2.2.2 t := by
  have h1 : liftQ hG (projQC hG v) = v := liftQ_projQ hG hv
  have h2 : liftQ hG (stW hG (projQC hG v)) = starQ v := by
    rw [stW, h1]; exact liftQ_projQ hG (lieCQuad_starQ hv)
  have h3 : liftQ hG (mixW hG t (projQC hG v)) = (1 / 2 : ℂ) • (v + starQ v) + (t / 2) • (v - starQ v) := by
    rw [mixW, map_add, map_smul, map_smul, map_add, map_sub, h1, h2]
  have hm : ∀ X : Matrix (Fin N) (Fin N) ℂ, (1 / 2 : ℂ) • (X + Xᴴ) + (t / 2) • (X - Xᴴ) = mixMat t X := fun X => by
    rw [mixMat, smul_smul]
    congr 2
    field_simp
  unfold pt Quad.mix
  rw [h3]
  refine congrArg (Quad.move U) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext μ x; exact hm _
  · funext μ ν x; exact hm _
  · funext x; exact hm _
  · funext μ x; exact hm _

end Mix

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞)

/-- The union of the cubes of `Z`. -/
abbrev gs (_ : FluctStep 𝔫 𝒢 𝒞) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Set 𝒢.Tr := gset 𝒢.S (n + 1) Z

/-- The configuration `U` of a representative, continued by one. -/
abbrev Ur (_ : FluctStep 𝔫 𝒢 𝒞) {Z : Set 𝒢.Tr} (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N) :
    Config N (SequenceAverages.N0 𝒢.S) := supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U

/-- **The quadruple of a representative**, with the forms `K`, `ψ` restricted to `Z`. -/
def repQ {Z : Set 𝒢.Tr} (q : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N)
    (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : Form1 N (SequenceAverages.N0 𝒢.S)) :
    Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N :=
  repQuad 𝒢.S n 𝔫.mw X.hmw X.hC q U (restrK 𝒢.S Z K) (restrψ 𝒢.S Z ψ) p

/-- **The coordinates of the quadruple of a representative.** -/
def repW {Z : Set 𝒢.Tr} (q : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N) (A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ)
    (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : Form1 N (SequenceAverages.N0 𝒢.S)) :
    QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) :=
  projQC hG (formValue 𝒢.S Z A', restrK 𝒢.S Z K, restrψ 𝒢.S Z ψ, (X.repQ q U K ψ p).p)

variable {Br : ℝ} {hBr : 1 ≤ Br} {α₀' α₁' : ℝ}

include X in
/-- `2(L^{n+1} + 2) < N₀`. -/
lemma two_lt : 2 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢.S := by
  have h1 := GridMaps.sixtyP_lt_N0 𝒢.S 𝒢.step.lt_k 𝒢.wide
  have h2 : 𝒢.S.L ^ (n + 1) ≤ 𝒢.S.L ^ (𝒢.S.mM + n) := Nat.pow_le_pow_right 𝒢.S.Lpos (by
    have h3 := X.A.heM
    have h4 := X.hmw
    change _ ≤ 𝔫.mw at h3
    change _ ≤ 𝒢.S.mM at h4
    omega)
  have h3 : 0 < 𝒢.S.L ^ (n + 1) := pow_pos 𝒢.S.Lpos _
  omega

include X in
/-- The configuration of a pair with a representative lies in `G^c`. -/
lemma pair_mem {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
    {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) (b : XBonds 𝒢.S Z) : q.1 b ∈ G.complexified := by
  rw [h.rep.rep b]
  refine G.complexified.mul_mem (Subgroup.subset_closure ⟨PairConcrete.aC 𝒢.S • A' b,
    (G.lieCSubmodule hG).smul_mem _ (h.rep.form_mem b), ?_⟩) (X.lieC (h.rep.real_mem b))
  rw [mul_smul]

/-- `U` has its values in `G` at every bond. -/
lemma Ur_mem {Z : Set 𝒢.Tr} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} (hU : ∀ b, U b ∈ G.carrier) (μ x) :
    X.Ur U μ x ∈ G.carrier := by
  show supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U μ x ∈ G.carrier
  unfold supportedConfigValue
  split_ifs
  · exact hU _
  · exact G.carrier.one_mem

/-- The coordinates of a representative have their values in `𝔤^c`. -/
lemma rep_lieC {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
    {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) :
    LieCQuad (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) G
      (formValue 𝒢.S Z A', restrK 𝒢.S Z K, restrψ 𝒢.S Z ψ, (X.repQ q U K ψ p).p) :=
  (repQuad_restr_mem n 𝔫.mw X.hmw X.hC hG X.lieC q (X.pair_mem h) U h.rep.real_mem A' h.rep.form_mem K ψ p h.div h.skew).1

/-- **The quadruple of the coordinates** is the one of the representative. -/
theorem pt_repW {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
    {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) :
    pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur U) (X.repW q U A' K ψ p) = X.repQ q U K ψ p := by
  have h1 := liftQ_projQ hG (X.rep_lieC h)
  unfold pt repW
  rw [h1]
  exact (repQuad_eq_move 𝒢.S n 𝔫.mw X.hmw X.hC q U A' h.rep.rep (restrK 𝒢.S Z K) (restrψ 𝒢.S Z ψ) p).symm

/-- **The radii `eq:fluctuation-space-radii`** of the theorem, `γ^f = gamF`. -/
structure SpaceRadii (_ : FluctStep 𝔫 𝒢 𝒞) (Br α₀' α₁' : ℝ) : Prop where
  pos₀ : 0 < α₀'
  pos₁ : 0 < α₁'
  sum : Br * α₀' + α₁' ≤ gamF 𝔫.CA 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp
  seven : 7 * α₀' ≤ R₀.L * α₀
  three : 3 * α₁' ≤ R₀.L * α₁
  five : 5 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * α₀' ≤ α₁

/-- **The radii at which the activities are formed**: those of the theorem with the room `8/7` of its proof. -/
structure Radii (_ : FluctStep 𝔫 𝒢 𝒞) (Br α₀' α₁' : ℝ) : Prop where
  pos₀ : 0 < α₀'
  pos₁ : 0 < α₁'
  sum : 7 * (Br * α₀' + α₁') < 8 * gamF 𝔫.CA 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp
  six : 6 * α₀' ≤ R₀.L * α₀
  two : 2 * α₁' ≤ R₀.L * α₁
  four : 4 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * α₀' ≤ α₁

/-- The conditions of `lem:space-admissible` for `|t| ≤ C_AM⁴`, with the room `8/7`. -/
lemma _root_.CoreLean.WalkFamilies.gamF_room {CA L M cΓ γ csp Br a₀ a₁ : ℝ} (hM : 1 ≤ M) (hCA : 0 ≤ CA)
    (hBr : 1 ≤ Br) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hs : 7 * (Br * a₀ + a₁) < 8 * gamF CA L M cΓ γ csp) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ CA * M ^ (4 : ℕ)) :
    (4 * M * Br * a₀ + 2 * (1 + t) * a₁ < L * cΓ ∧ 7 * (1 + t) * a₀ < γ) ∧ Br * a₀ + a₁ ≤ csp := by
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + CA * M ^ (4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (L * cΓ) γ := ⟨_, rfl⟩
  have hD1 : 1 + t ≤ D := by linarith only [hD, ht]
  have hD0 : 1 ≤ D := by linarith only [hD1, ht0]
  have hMD : 0 < 8 * M * D := by positivity
  have h1 : gamF CA L M cΓ γ csp ≤ m / (8 * M * D) := by unfold gamF; rw [hm, hD]; exact min_le_left _ _
  have h2 : gamF CA L M cΓ γ csp ≤ csp / 2 := by unfold gamF; exact min_le_right _ _
  have hs0 : 0 < Br * a₀ + a₁ := by positivity
  have h3 : 7 * (Br * a₀ + a₁) * (M * D) < m := by
    have h4 : 7 * (Br * a₀ + a₁) < 8 * (m / (8 * M * D)) := hs.trans_le (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have h5 := mul_lt_mul_of_pos_right h4 (show 0 < M * D by positivity)
    refine h5.trans_eq ?_
    field_simp
  have hBa : a₀ ≤ Br * a₀ := le_mul_of_one_le_left ha₀.le hBr
  have hM0 : 0 < M := by linarith only [hM]
  have hD00 : 0 < D := by linarith only [hD0]
  refine ⟨⟨?_, ?_⟩, by linarith only [hs, h2, hs0]⟩
  · have e1 : 4 * M * Br * a₀ ≤ 4 * (Br * a₀ * (M * D)) := by
      have h6 := mul_le_mul_of_nonneg_left hD0 (show 0 ≤ 4 * (Br * a₀ * M) by positivity)
      linarith only [h6]
    have e2 : 2 * (1 + t) * a₁ ≤ 2 * (a₁ * (M * D)) := by
      have h6 : 1 + t ≤ M * D := hD1.trans (le_mul_of_one_le_left hD00.le hM)
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * a₁ by positivity)
      linarith only [h7]
    have h8 : 0 < Br * a₀ * (M * D) := by positivity
    have h9 : 0 < a₁ * (M * D) := by positivity
    have h10 : m ≤ L * cΓ := hm ▸ min_le_left _ _
    linarith only [e1, e2, h3, h8, h9, h10]
  · have h6 : 1 + t ≤ M * D := hD1.trans (le_mul_of_one_le_left hD00.le hM)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 7 * a₀ by positivity)
    have h8 := mul_le_mul_of_nonneg_right hBa (show 0 ≤ M * D by positivity)
    have h9 : 0 < a₁ * (M * D) := by positivity
    have h10 : m ≤ γ := hm ▸ min_le_right _ _
    linarith only [h7, h8, h9, h3, h10]

include X in
lemma one_le_M : (1 : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := one_le_pow₀ (by exact_mod_cast 𝒢.S.Lpos)

include X in
lemma CA_nonneg : 0 ≤ 𝔫.CA := (by norm_num : (0 : ℝ) ≤ 2).trans X.act.2.2.1

/-- The radii satisfy `eq:localised-space-radii`. -/
lemma Radii.loc {X : FluctStep 𝔫 𝒢 𝒞} (hr : X.Radii Br α₀' α₁') (hBr : 1 ≤ Br) :
    LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ 𝔫.csp 𝔫.C₁₈ α₀' α₁' :=
  ⟨hr.pos₀, hr.pos₁, (gamF_room X.one_le_M X.CA_nonneg hBr hr.pos₀ hr.pos₁ hr.sum le_rfl
    (mul_nonneg X.CA_nonneg (by have := X.one_le_M; positivity))).2, hr.six, hr.two, hr.four⟩

/-- The radii of the theorem are radii of the activities. -/
lemma SpaceRadii.radii {X : FluctStep 𝔫 𝒢 𝒞} (hr : X.SpaceRadii Br α₀' α₁') (hBr : 1 ≤ Br) (hC : 0 ≤ 𝔫.C₁₈) :
    X.Radii Br α₀' α₁' where
  pos₀ := hr.pos₀
  pos₁ := hr.pos₁
  sum := by
    have h1 := hr.sum
    have h2 : 0 < Br * α₀' + α₁' := add_pos (mul_pos (by linarith only [hBr]) hr.pos₀) hr.pos₁
    linarith only [h1, h2]
  six := by linarith only [hr.seven, hr.pos₀]
  two := by linarith only [hr.three, hr.pos₁]
  four := by
    have h1 : 0 ≤ 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * α₀' := mul_nonneg (mul_nonneg hC (by positivity)) hr.pos₀.le
    linarith only [hr.five, h1]

lemma sub_omega {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) : X.gs Z ⊆ 𝒢.S.Ω (n + 1) :=
  ((gset_subset_iff 𝒢.step.lt_k).2 hZ).trans (X.gset_ΛF.subset.trans X.inner.sub)

/-- The conditions of `lem:space-admissible` hold at a representative. -/
theorem adm_rep {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hr : X.Radii Br α₀' α₁')
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) α₀' α₁' q U A' K ψ p) :
    Admissible X.A.hD 𝔫.F.RW (𝔫.F.dom G 𝔫.γ (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) n (hM := X.A.hM) (hR := X.A.hR))
        (X.A.Zm Z) (X.repQ q U K ψ p) ∧
      ∀ t : ℂ, ‖t‖ ≤ 𝔫.CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) →
        Admissible X.A.hD 𝔫.F.RW (𝔫.F.dom G 𝔫.γ (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) n (hM := X.A.hM) (hR := X.A.hR))
          (X.A.Zm Z) (Quad.mix (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (X.Ur U) (formValue 𝒢.S (X.gs Z) A')
            (restrK 𝒢.S (X.gs Z) K) (restrψ 𝒢.S (X.gs Z) ψ) (X.repQ q U K ψ p).p t) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := X.dom
  have hβ : 𝒢.Q.βd = ν.βd := 𝒢.numbers.βd_eq
  have hg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 𝔫.CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) →
      4 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br * α₀' + 2 * (1 + t) * α₁' < 𝒢.S.L * 𝔫.F.cGam' ∧ 7 * (1 + t) * α₀' < 𝔫.γ := fun {t} h0 h1 =>
    (gamF_room X.one_le_M X.CA_nonneg hBr hr.pos₀ hr.pos₁ hr.sum h0 h1).1
  have h0 := hg le_rfl (mul_nonneg X.CA_nonneg (by positivity))
  rw [add_zero, mul_one, mul_one] at h0
  obtain ⟨H1, -, H2⟩ := space_admissible_T G hG 𝒢.S n X.A.h28 𝒢.step.lt_k (𝒢.step.empty (n + 2) (by omega)) 𝔫.mw 𝔫.F.RW
    X.hmw X.A.size X.hC X.A.hM X.A.hR X.A.hD 𝔫.F.ccube 𝔫.F.cE 𝔫.F.cGam 𝔫.F.cGam' 𝔫.γ 𝔫.F.β 𝒢.Q.βd 𝔫.F.RX d1 d2 d3 d4 d5
    d6 d7 (hβ ▸ d8) (hβ ▸ d9) (X.gs Z) (X.sub_omega hZ) (isCubeUnion_gset 𝒢.step.lt_k Z) α₀' α₁' α₀' Br hr.pos₀ hr.pos₁
    hr.pos₀ hBr h0.1 h0.2 q U A' (restrK 𝒢.S (X.gs Z) K) (restrψ 𝒢.S (X.gs Z) ψ) p h.rep.rep h.rep.real_mem h.boxes
    h.rep.form_mem h.rep.form_sup h.rep.form_grad (h.div.congr_forms X.two_lt (restrK_agree K) (restrψ_agree ψ))
    (restrK_skew h.skew)
  exact ⟨H1, fun t ht => H2 t (hg (norm_nonneg t) ht).1 (hg (norm_nonneg t) ht).2⟩

/-- **The quadruples `q_t` of a representative are admissible on `Z^-`** for `|t| ≤ C_AM⁴` (`lem:space-admissible`). -/
theorem adm_repW {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hr : X.Radii Br α₀' α₁')
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) α₀' α₁' q U A' K ψ p) :
    X.A.AdmT Z 𝔫.CA (X.Ur U) (X.repW q U A' K ψ p) := fun t ht => by
  unfold repW
  rw [mix_eq (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (X.Ur U) (X.rep_lieC h) t]
  exact (X.adm_rep hZ hr h).2 t ht

/-- The quadruple of a representative is one of the core. -/
lemma ok_rep {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
    {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) : VOk G (X.repQ q U K ψ p) :=
  ⟨fun μ x => pairConfig_mem 𝒢.S (X.pair_mem h) μ x, restrK_skew h.skew⟩

/-- The second entry of the quadruple at the interior bonds of `Z`. -/
lemma J_rep {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
    {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) {μ : Fin 4} {x : Site (SequenceAverages.N0 𝒢.S)}
    (hI : IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) μ x) : (X.repQ q U K ψ p).J μ x = formValue 𝒢.S Z q.2 μ x :=
  q1_current_interior hG 𝒢.S q U (restrK 𝒢.S Z K) (restrψ 𝒢.S Z ψ) p
    (h.div.congr_forms X.two_lt (restrK_agree K) (restrψ_agree ψ)) μ x hI

/-- `Z^-` consists of sites of `Z`. -/
lemma Zm_fine (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : X.A.Zm Z ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := fun _ hx => hx.1

/-- **Two representatives of one pair** give quadruples with the same pair on `Z^-`. -/
theorem samePair_rep {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF)
    {Br₂ : ℝ} {hBr₂ : 1 ≤ Br₂} {α₀₂ α₁₂ : ℝ} (hr : X.Radii Br α₀' α₁') (hr₂ : X.Radii Br₂ α₀₂ α₁₂)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U U₂ : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' A₂ : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K K₂ : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ ψ₂ : Form0 N (SequenceAverages.N0 𝒢.S)} {p p₂ : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) α₀' α₁' q U A' K ψ p) (h₂ : 𝒢.StepRep Br₂ hBr₂ (X.gs Z) α₀₂ α₁₂ q U₂ A₂ K₂ ψ₂ p₂) :
    X.A.SamePair Z (X.repQ q U K ψ p) (X.repQ q U₂ K₂ ψ₂ p₂) where
  ok := X.ok_rep h
  ok' := X.ok_rep h₂
  adm := (X.adm_rep hZ hr h).1
  adm' := (X.adm_rep hZ hr₂ h₂).1
  U_eq := fun _ _ _ _ => rfl
  J_eq := fun μ x hx => by
    have hI : IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x :=
      isInteriorBond_of_six fun ν hν => by
        obtain ⟨h1, h2⟩ := hx ν hν
        exact ⟨⟨X.Zm_fine Z h1.1, X.Zm_fine Z h1.2.1, X.Zm_fine Z h1.2.2.1, X.Zm_fine Z h1.2.2.2⟩,
          ⟨X.Zm_fine Z h2.1, X.Zm_fine Z h2.2.1, X.Zm_fine Z h2.2.2.1, X.Zm_fine Z h2.2.2.2⟩⟩
    exact (X.J_rep h₂ hI).trans (X.J_rep h hI).symm

end FluctStep

end WalkFamilies
end CoreLean
