module

public import CoreLean.ParamLocD
public import CoreLean.ParamFieldT
import all CoreLean.RetainedLandauDivergenceInverse

@[expose] public section

/-! # The function of a triple under a correspondence of two settings

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the function of the fluctuation with parameters
is the function of the triple which they form" (`prop:parameter-field`), so it is carried as soon as the triple and the
objects of its equations are. For two settings on tori `𝕋`, `𝕋'` with sets `Z`, `Z'`, a linear map `Θ_F` of the
supported forms on `Z` to those on `Z'` and a map `Θ_R` of the rows of `Z` to those of `Z'` which intertwine
* the operators: `H'(Θ_Rν) = Θ_F(Hν)`, `H₀'(Θ_Rν) = Θ_F(H₀ν)`, `G̃'(Θ_Fg) = Θ_F(G̃g)`,
* the remainder of the constraint: `𝖢'(Θ_FY) = Θ_R𝖢(Y)` for `Y` near `0`,
* the compressed quadratic operator and the gradients formed with the canonical linearising steps,
and which do not increase the norms (`u[·]`, the field norm, the layer norm) and keep the values in `𝔤^c`, the canonical
linearising step, fixed point, and reconstructed solution of the second setting at the images are the images of those
of the first: the image of the object of the first setting satisfies the conditions which determine the object of the
second (`tripleDcan_eq_of`, `tripleFcan_eq_of`, by the conclusions of `prop:triple-set` in the second setting), and it
exists by those in the first. The linearising steps `t ↦ D(tA)` of the two settings are holomorphic on `[0, 1]` and
`D(0) = 0`, so the correspondence of the remainders is needed only near `0` (`tripleDcan_transport`).
* `tripleDcan_transport`, `tripleFcan_transport`, `tripleSolCan_transport`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators WalkLocal

variable {N : ℕ} [NeZero N] {S S' : SeqDom} {G : GaugeGroup N}

local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {Z' : Set (Tor (ellT S'.L S'.mT))}
  {q₀ : E} {q₀' : E'} {V : E → Config N (SequenceAverages.N0 S)} {V' : E' → Config N (SequenceAverages.N0 S')}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {s' : E' → Form2 N (SequenceAverages.N0 S') × Form0 N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')}
  {op : E → RetainedTripleSetOperators hG Z} {op' : E' → RetainedTripleSetOperators hG Z'}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace (S := S) hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}
  {D' : E' × retainedTripleFineSpace (S := S') hG Z' → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical linearising step is carried** (see the module documentation). -/
theorem tripleDcan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (ΘR : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ ν, (op' q₀').H (ΘR ν) = ΘF ((op q₀).H ν))
    (hRem : ∀ᶠ Y in 𝓝 (0 : retainedTripleFineSpace (S := S) hG Z),
      retainedTripleSetRemainder Z' (V' q₀') (ΘF Y).val = ΘR (retainedTripleSetRemainder Z (V q₀) Y.val))
    (hRan : ∀ ν, AnalyticAt ℂ ΘR ν)
    (hRL : ∀ ν, (∀ c, ν c ∈ G.lieC) → ∀ c, ΘR ν c ∈ G.lieC)
    (hRb : ∀ ν, retainedTripleSetLayerNorm Z' (fun _ => 1) (ΘR ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν)
    (hu : ∀ A : retainedTripleFineSpace (S := S) hG Z, u[(ΘF A).val] ≤ u[A.val])
    (A : retainedTripleFineSpace (S := S) hG Z) (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) (ΘF A) =
      ΘR (tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A) := by
  have hFP0 := hFP
  have hFP0' := hFP'
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0 hFP0'
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B with ha₃
  have ha3' : retainedLinearisingRadius S'.L c₄ κ κ' B = a₃ := by rw [hLL]
  have hA' : u[(ΘF A).val] ≤ retainedLinearisingRadius S'.L c₄ κ κ' B := by
    rw [ha3']; exact (hu A).trans hA
  rw [tripleDcan_eq_base hFP hA, tripleDcan_eq_base hFP' hA']
  -- where the remainders correspond, the image of the step solves the problem of the second setting
  have hstep : ∀ Y : retainedTripleFineSpace (S := S) hG Z, u[Y.val] ≤ a₃ →
      retainedTripleSetRemainder Z' (V' q₀') (ΘF (Y - (op q₀).H (D (q₀, Y)))).val =
        ΘR (retainedTripleSetRemainder Z (V q₀) (Y - (op q₀).H (D (q₀, Y))).val) →
      D' (q₀', ΘF Y) = ΘR (D (q₀, Y)) := by
    intro Y hY hRY
    obtain ⟨-, hEq, hLie, hb, -⟩ := hFP0.1 Y hY
    obtain ⟨-, -, -, -, hUni'⟩ := hFP0'.1 (ΘF Y) (by rw [ha3']; exact (hu Y).trans hY)
    have he : D (q₀, Y) = retainedTripleSetRemainder Z (V q₀) (Y - (op q₀).H (D (q₀, Y))).val := hEq.self_of_nhds
    have hfix : ΘR (D (q₀, Y)) =
        retainedTripleSetRemainder Z' (V' q₀') (ΘF Y - (op' q₀').H (ΘR (D (q₀, Y)))).val := by
      rw [hH, ← map_sub, hRY, ← he]
    exact (hUni' _ (hRL _ hLie) (by rw [ha3']; exact (hRb _).trans hb) hfix).symm
  -- the forms `tA`, `|t| ≤ 1`
  have hsm : ∀ t : ℂ, ‖t‖ ≤ 1 → u[(t • A).val] ≤ a₃ := fun t ht => by
    have h0 : 0 ≤ u[A.val] := landauValueNorm_nonneg _ (fun _ => zero_le_one) _ _
    have h1 : u[(t • A).val] ≤ ‖t‖ * u[A.val] := landauValueNorm_smul_le _ _ t A.val
    exact h1.trans ((mul_le_of_le_one_left h0 ht).trans hA)
  have hline : ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ (fun t : ℂ => D (q₀, t • A)) t := fun t ht => by
    have hD := (hFP0.1 (t • A) (hsm t ht)).1
    exact hD.comp_of_eq (f := fun t : ℂ => (q₀, t • A)) (analyticAt_const.prod (analyticAt_id.smul analyticAt_const)) rfl
  have hline' : ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ (fun t : ℂ => D' (q₀', ΘF (t • A))) t := fun t ht => by
    have hD := (hFP0'.1 (t • ΘF A) (by rw [ha3', ← map_smul]; exact (hu _).trans (hsm t ht))).1
    have h := hD.comp_of_eq (f := fun t : ℂ => (q₀', t • ΘF A))
      (analyticAt_const.prod (analyticAt_id.smul analyticAt_const)) rfl
    simpa only [Function.comp_def, map_smul] using h
  -- the step vanishes at the form `0`
  have hD0 : D (q₀, 0) = 0 := by
    have hz : u[(0 : retainedTripleFineSpace (S := S) hG Z).val] ≤ a₃ := by
      simpa only [zero_smul] using hsm 0 (by simp)
    obtain ⟨-, -, -, hb, hUni⟩ := hFP0.1 0 hz
    refine (hUni 0 (fun c => by rw [Pi.zero_apply]; exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)) ?_ ?_).symm
    · refine Real.sSup_le ?_ ((landauValueNorm_nonneg _ (fun _ => zero_le_one) _ _).trans hz)
      rintro _ ⟨c, rfl⟩
      rw [Pi.zero_apply, norm_zero, mul_zero]
      exact (landauValueNorm_nonneg _ (fun _ => zero_le_one) _ _).trans hz
    · rw [map_zero, sub_zero]
      funext c
      show _ = (c.val.ac : ℂ)⁻¹ • _
      rw [ZeroMemClass.coe_zero, RemainderLink.Cseq_zero, smul_zero]; rfl
  -- near `t = 0` the two steps correspond
  have hnear : (fun t : ℂ => D' (q₀', ΘF (t • A))) =ᶠ[𝓝 0] fun t : ℂ => ΘR (D (q₀, t • A)) := by
    have hc : Tendsto (fun t : ℂ => t • A - (op q₀).H (D (q₀, t • A))) (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun t : ℂ => t • A - (op q₀).H (D (q₀, t • A))) 0 :=
        (continuousAt_id.smul continuousAt_const).sub
          ((LinearMap.continuous_of_finiteDimensional (op q₀).H).continuousAt.comp (hline 0 (by simp)).continuousAt)
      have h2 := h1.tendsto
      simpa only [zero_smul, hD0, map_zero, sub_zero] using h2
    filter_upwards [hc.eventually hRem, Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht ht1
    exact hstep (t • A) (hsm t (mem_ball_zero_iff.1 ht1).le) ht
  -- both are holomorphic on `[0, 1]`
  have hseg : ∀ t ∈ segment ℝ (0 : ℂ) 1, ‖t‖ ≤ 1 := fun t ht =>
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp) ht)
  have key := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := segment ℝ (0 : ℂ) 1)
    (fun t ht => hline' t (hseg t ht)) (fun t ht => (hRan _).comp (hline t (hseg t ht)))
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hnear (right_mem_segment ℝ (0 : ℂ) 1)
  simpa only [one_smul, Function.comp_def] using key

/-- **The canonical fixed point is carried** (see the module documentation). -/
theorem tripleFcan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (hGr : ∀ g, (op' q₀').green (ΘF g) = ΘF ((op q₀).green g))
    (hQ : ∀ Ab : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleCompress hG Z' (retainedTripleSetQuadraticOperator hG Z' (V' q₀')
        (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀') (ΘF Ab).val) =
      ΘF (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)))
    (hgr : ∀ X : retainedTripleFineSpace (S := S) hG Z, u[X.val] ≤ 2 * a₅ →
      retainedTripleSetGradient hG Z' (V' q₀') (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀')
        (fun Y => tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
          (retainedTripleCompress hG Z' Y)) (ΘF X) =
      ΘF (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X))
    (hN : ∀ A : retainedTripleFineSpace (S := S) hG Z,
      landauFieldNorm (V' q₀') (fun _ => 1) (ΘF A).val ≤ landauFieldNorm (V q₀) (fun _ => 1) A.val)
    (Abar f : retainedTripleFineSpace (S := S) hG Z)
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    tripleFcan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) a₅ (ΘF Abar) (ΘF f) =
      ΘF (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f) := by
  have h4' : 4 * a₅ ≤ retainedLinearisingRadius S'.L c₄ κ κ' B := by rw [hLL]; exact h4
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f
  obtain ⟨hFb, hfix, -⟩ := tripleFcan_spec hFP ha₅ h4 hAbar hf
  have hAbar' := (hN Abar).trans hAbar
  have hf' := (hN f).trans hf
  have hsz : u[(F + Abar).val] ≤ 2 * a₅ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Abar.val
    have h3 : ((F + Abar : retainedTripleFineSpace (S := S) hG Z) : Form1 N (SequenceAverages.N0 S)) = F.val + Abar.val := rfl
    rw [h3]
    linarith only [h1, h2, hFb, hAbar]
  -- the image of the fixed point is a fixed point of the map of the second setting
  have hfixT : tripleFixedMapCan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
      (ΘF Abar) (ΘF f) (ΘF F) = ΘF F := by
    have hfix2 : tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f F = F := hfix
    conv_rhs => rw [← hfix2]
    unfold tripleFixedMapCan
    rw [← map_add, hgr _ hsz, hQ, hGr, hGr, map_sub, map_add, map_neg]
  exact tripleFcan_eq_of hFP' ha₅ h4' hAbar' hf' (ΘF F) ((hN F).trans hFb) hfixT

/-- **The reconstructed solution is carried** (see the module documentation). -/
theorem tripleSolCan_transport
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀' V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hLL : S'.L = S.L) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ΘF : retainedTripleFineSpace (S := S) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := S') hG Z')
    (ΘR : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) → (retainedTripleSetRows (S := S') Z' → Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ ν, (op' q₀').H (ΘR ν) = ΘF ((op q₀).H ν))
    (hH₀ : ∀ ν, (op' q₀').H₀ (ΘR ν) = ΘF ((op q₀).H₀ ν))
    (hGr : ∀ g, (op' q₀').green (ΘF g) = ΘF ((op q₀).green g))
    (hRem : ∀ᶠ Y in 𝓝 (0 : retainedTripleFineSpace (S := S) hG Z),
      retainedTripleSetRemainder Z' (V' q₀') (ΘF Y).val = ΘR (retainedTripleSetRemainder Z (V q₀) Y.val))
    (hRan : ∀ ν, AnalyticAt ℂ ΘR ν)
    (hRL : ∀ ν, (∀ c, ν c ∈ G.lieC) → ∀ c, ΘR ν c ∈ G.lieC)
    (hRb : ∀ ν, retainedTripleSetLayerNorm Z' (fun _ => 1) (ΘR ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν)
    (hu : ∀ A : retainedTripleFineSpace (S := S) hG Z, u[(ΘF A).val] ≤ u[A.val])
    (hQ : ∀ Ab : retainedTripleFineSpace (S := S) hG Z,
      retainedTripleCompress hG Z' (retainedTripleSetQuadraticOperator hG Z' (V' q₀')
        (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀') (ΘF Ab).val) =
      ΘF (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Ab.val)))
    (hgr : ∀ X : retainedTripleFineSpace (S := S) hG Z, u[X.val] ≤ 2 * a₅ →
      retainedTripleSetGradient hG Z' (V' q₀') (retainedTripleSource (V' q₀') (s' q₀')) (op' q₀')
        (fun Y => tripleDcan hG Z' (V' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B)
          (retainedTripleCompress hG Z' Y)) (ΘF X) =
      ΘF (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X))
    (hN : ∀ A : retainedTripleFineSpace (S := S) hG Z,
      landauFieldNorm (V' q₀') (fun _ => 1) (ΘF A).val ≤ landauFieldNorm (V q₀) (fun _ => 1) A.val)
    (𝔟 : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ) (f : retainedTripleFineSpace (S := S) hG Z)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    tripleSolCan hG Z' (V' q₀') (s' q₀') (op' q₀') (retainedLinearisingRadius S'.L c₄ κ κ' B) a₅ (ΘR 𝔟) (ΘF f) =
      ΘF (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Bb := (op q₀).H₀ 𝔟
  have hFF := tripleFcan_transport hFP hFP' hLL ha₅ h4 ΘF hGr hQ hgr hN Bb f hB hf
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Bb f
  obtain ⟨hFb, -, -⟩ := tripleFcan_spec hFP ha₅ h4 hB hf
  have hsz : u[(F + Bb).val] ≤ a₃ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Bb.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Bb.val
    have h3 : ((F + Bb : retainedTripleFineSpace (S := S) hG Z) : Form1 N (SequenceAverages.N0 S)) = F.val + Bb.val := rfl
    rw [h3]
    linarith only [h1, h2, hFb, hB, h4, ha₅]
  have hD := tripleDcan_transport hFP hFP' hLL ΘF ΘR hH hRem hRan hRL hRb hu (F + Bb) hsz
  unfold tripleSolCan
  simp only
  rw [retainedTripleCompress_self, retainedTripleCompress_self, hH₀, hFF, ← map_add, hD, hH, ← map_sub]

end WalkFamilies
end CoreLean
