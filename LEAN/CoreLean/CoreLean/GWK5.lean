module

public import CoreLean.GWK4
public import CoreLean.GWG1
public import CoreLean.LocalUnitsHoloV2
public import CoreLean.LocalUnitsCov

@[expose] public section

/-! # `lem:g-walks`: (W2) of `K(h_□)G_□h_□`, and terms of one cube local on `□̃^{r+9}`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms satisfy (W2) as in the proof of
`lem:scalar-block-inverse-walks`. For `K(h_□)G_□h_□`:
* `gwK_gauge`: `K(h_□)G_□h_□(𝐔^u)Ad_uJ = Ad_u K(h_□)G_□h_□(𝐔)J`, given the covariance of `G_□` and of `A_s` at the bonds
  whose stencil meets `{h_□ ≠ 0}` (at the other bonds the commutator vanishes), as in `unitV_cov`;
* `gwK_analyticAt`: holomorphy along the moves, given the analyticity of `G_□` and of `Q` at the layer bonds near `□`
  (`vcomm_analyticAt`).
Since the commutator reads `Q` at the boxes through a bond, `K(h_□)G_□h_□` is local on `□̃⁹`, not on `□̃⁵`:
`one_cube_family_gen9` is `one_cube_family_gen` with the locality on `□̃^{r+9}`, the set `X` of the walk `((□, r))`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SFBounds SequenceOperators
  SmallFieldBlocks CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section OneCube9

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ}

open scoped Classical

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]

/-- **`one_cube_family_gen` with the locality on `□̃^{r+9}`.** -/
theorem one_cube_family_gen9 {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)]
    (G : GaugeGroup N) (r : ℕ) (hr : r ≤ RW)
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂) (cw b : ℝ) (p : ℤ) (δ : ℝ) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (h0 : ∀ U X, HasBlockBound κ₁ κ₂ U ((0 : E₁ →L[ℂ] E₂) : E₁ → E₂) X b p δ)
    (hact0 : ∀ u, κ₂.act u 0 = 0)
    (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      Config N (SequenceAverages.N0 S) → E₁ →ₗ[ℂ] E₂)
    (hloc : ∀ q hq (U U' : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ enl q (r + 9) → x + unit _ μ ∈ enl q (r + 9) → U μ x = U' μ x) → op q hq U = op q hq U')
    (hholo : ∀ q hq (U : Config N (SequenceAverages.N0 S)) v, Quad.move U v ∈ QSmall G cw 9 q →
      ∀ f, AnalyticAt ℂ (fun v' => op q hq (Quad.move U v').U f) v)
    (hcov : ∀ q hq (Φ : Quad S N) (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.complexified) →
      Φ ∈ QSmall G cw 9 q → Φ.gauge u ∈ QSmall G cw 9 q →
      ∀ f, op q hq (Φ.U.gauge u) (κ₁.act u f) = κ₂.act u (op q hq Φ.U f))
    (hbb : ∀ q hq (Φ : Quad S N), Φ ∈ QSmall G cw 9 q →
      HasBlockBound κ₁ κ₂ Φ.U (op q hq Φ.U) (enl q (r + 4)) b p δ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ ω (fun _ => b)
        (fun q => oneCubeG hD op q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD op q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), oneCubeG hD op q Φ) := by
  refine walk_calculus_i G r hr κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ (oneCubeG hD op) hb hδ
    hn ?_ ?_ ?_ ?_
  · intro q Φ Φ' h
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · rw [dif_pos hq, dif_pos hq]
      rw [hloc q hq Φ.U Φ'.U fun μ x hx hx' => (h.2.1 μ x hx hx').1]
    · rw [dif_neg hq, dif_neg hq]
  · intro q U v hΦ
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq]
      exact WalkLocal.triple_linear_family_analyticAt (F := fun v' => op q hq (Quad.move U v').U)
        (hholo q hq U v (adm_qsmall hq r hΦ))
    · simp only [dif_neg hq]
      exact analyticAt_const
  · intro q Φ u hu hΦ hΦ' f
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      exact hcov q hq Φ u hu (adm_qsmall hq r hΦ) (adm_qsmall hq r hΦ') f
    · simp only [dif_neg hq, ContinuousLinearMap.zero_apply]
      exact (hact0 u).symm
  · intro q Φ hΦ
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      exact hbb q hq Φ (adm_qsmall hq r hΦ)
    · simp only [dif_neg hq]
      exact h0 Φ.U _

end OneCube9

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **(W2), covariance of `K(h_□)G_□h_□`.** -/
theorem gwK_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hGcov : ∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (hAcov : ∀ (A : Form1 N (SequenceAverages.N0 S)) μ x,
      (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      WalkLocal.Asop S hG (U.gauge u) (AdF1 u A) μ x = Ad (u x) (WalkLocal.Asop S hG U A μ x))
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwK hG hM hR hme heM hD (U.gauge u) q (AdF1 u J) = AdF1 u (gwK hG hM hR hme heM hD U q J) := by
  have hAd0 : ∀ x, Ad (u x) (0 : Mat) = 0 := fun x => by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
  rw [gwK_eq_comm, gwK_eq_comm, HL_AdF1, hGcov]
  generalize vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J) = w
  funext μ x
  show _ = Ad (u x) _
  by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
  · show ((hWDir S hM hR hD q x : ℝ) : ℂ) • WalkLocal.Asop S hG (U.gauge u) (AdF1 u w) μ x -
        WalkLocal.Asop S hG (U.gauge u) (HL (hWDir S hM hR hD q) (AdF1 u w)) μ x =
      Ad (u x) (((hWDir S hM hR hD q x : ℝ) : ℂ) • WalkLocal.Asop S hG U w μ x -
        WalkLocal.Asop S hG U (HL (hWDir S hM hR hD q) w) μ x)
    rw [HL_AdF1, hAcov w μ x ha, hAcov _ μ x ha, Ad_sub, Ad_smul]
  · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
      fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
    rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) _ _ μ x h0,
      retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) _ _ μ x h0, hAd0]

/-- **(W2), holomorphy of `K(h_□)G_□h_□`** along the moves. -/
theorem gwK_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hGs : ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v)
    (hQG : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ B : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun v' => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (Quad.move U v').U B c) v)
    (J : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => gwK hG hM hR hme heM hD (Quad.move U v').U q J) v := by
  have hU := move_val_analyticAt U v
  have hM' : AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (retainedVectorCommutator hG (Quad.move U v').U (hWDir S hM hR hD q))) v :=
    WalkLocal.triple_linear_family_analyticAt fun B =>
      vcomm_analyticAt hD hG hq hML hRMS hmM (fun v' => (Quad.move U v').U) hU hQG B
  have hw := hGs (HL (hWDir S hM hR hD q) J)
  have h := SFAnalytic.clm_apply_analyticAt hM' hw
  refine h.congr (Filter.Eventually.of_forall fun v' => ?_)
  rfl

end WalkFamilies
end CoreLean

end
