module

public import CoreLean.NearData
public import CoreLean.CubeLayer
public import CoreLean.LP4j

@[expose] public section

/-! # `prop:near-pairs`, NP3: `□^{∼2}` lies in the top layer of `𝖲_j`, and the condition (ii)

Proof of `prop:near-pairs`, "The representative": "A domain `X ∈ 𝐃_j` with `X ⊂ □^{∼2}` lies in the layer `j` of `𝖲_j`,
and by part (ii) of the theorem `a_j‖𝓗‖` and `a_j²‖∇_{id}𝓗‖` are at most `B₆‖B''‖_∞ ⩽ α₁` on `X`, which is (ii)."

`□^{∼2} ⊂ □^{∼4}` (`tildeIter_mono`) lies in the domain of the index `n + 1` of the minimal sequence of `□₀`
(`cube4_subset_top`), hence in that of every index `j ⩽ n + 1` (the domains decrease), and its fine points have the
scale `j` in the minimal sequence of the order `j` (`sc_near`, as `sc_cube4`). There the block spacing is `a_j`, and the
bound of the field of the chart, `‖𝓗(B)‖_{∞,*} ⩽ C_mm‖B‖` (`RetainedSupportMovedMinimiserAt`, whose gradient term is
`∇_{id}𝓗 = gradU`), gives `a_j‖𝓗(B)(x)‖ ⩽ C_mm‖B‖` and `a_j²‖∇_{id}𝓗(B)(x)‖ ⩽ C_mm‖B‖` at the sites of `□^{∼2}`
(`near_form_bounds`).
* `cube2_subset_top`, `sc_near`, `near_form_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  StepCubes WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`□^{∼2}` lies in the domain of every index `j ⩽ n + 1` of the minimal sequence of `□₀`.** -/
theorem cube2_subset_top {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hjn : j ≤ n + 1) :
    cube2 S n k ⊆ minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) j := by
  intro x hx
  have h4 : x ∈ cube4 S n k := tildeIter_mono S _ (stepCube S n k) (by norm_num : 2 ≤ 4) hx
  have htop := cube4_subset_top S (by omega) k Q.m₁_le hM h4
  have hD := (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Ω_anti hjn
  rw [minimalSeq_Ω hn Q.mc_le le_rfl, minimalSeq_Ω hn Q.mc_le hjn] at hD
  exact hD htop

/-- **The fine points of `□^{∼2}` have the scale `j` in the minimal sequence of `□₀` of the order `j`.** -/
theorem sc_near {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n + 1) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ cube2 S n k) :
    (nearT S Q n k j hj).toDomSeq.sc x = j := by
  have htop := cube2_subset_top S Q hn k hM hjn hx
  have hmem : ∀ i, x ∈ (nearT S Q n k j hj).toDomSeq.Ω i ↔
      S.ef x ∈ (if i ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) i else ∅) := fun _ => Iff.rfl
  refine le_antisymm ?_ (((nearT S Q n k j hj).toDomSeq.mem_iff x j).1 ((hmem _).2 (by rw [if_pos le_rfl]; exact htop)))
  by_contra hlt
  have h := (hmem _).1 ((nearT S Q n k j hj).toDomSeq.mem_sc x)
  rw [if_neg (by omega)] at h
  exact Set.notMem_empty _ h

/-- **`a_j‖𝓗(B)‖` and `a_j²‖∇_{id}𝓗(B)‖` at most `C_mm‖B‖` on `□^{∼2}`.** -/
theorem near_form_bounds {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n + 1) (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ cube2 S n k) :
    (∀ μ, sp S.L S.k j * ‖nearH c B μ x‖ ≤ Q.P.Cmm * ‖B‖) ∧
      ∀ q : Fin 4 × Fin 4, sp S.L S.k j ^ 2 *
        ‖Transports.gradU (aC S) (fun _ _ => 1) (nearH c B) q x‖ ≤ Q.P.Cmm * ‖B‖ := by
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, hland, -⟩ := hAll B hB hBl
  have hn3 : ∀ f : Fin 4 → Site (SequenceAverages.N0 S) → Mat,
      0 ≤ landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3) f := fun f => by
    have h := le_landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3) f 0 x
    simp only [landauSiteWeight, one_mul] at h
    exact le_trans (mul_nonneg (Real.rpow_nonneg (vectorBlockSpacing_pos _ _).le _) (norm_nonneg _)) h
  -- `‖𝓗(B)‖_{∞,*} ⩽ C_mm‖B‖`, in the terms of the chart (the trivial real part `U₀` of the chart)
  have hF := le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (hn3 _)) (hn3 _)) hland
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = fun _ _ => 1 := by
    funext μ y
    unfold supportedConfigValue nearOne restrictSupport
    split_ifs <;> rfl
  -- the block spacing at the points of `□^{∼2}` is `a_j`
  have hsc := sc_near S Q hn k hM hj hjn x hx
  have hvbs : vectorBlockSpacing (nearT S Q n k j hj) x = sp S.L S.k j := by
    unfold vectorBlockSpacing
    rw [hsc]
    show eta S.L S.k * (S.L : ℝ) ^ j = (S.L : ℝ) ^ j * eta S.L S.k
    ring
  refine ⟨fun μ => ?_, fun q => ?_⟩
  · have hle := le_landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-1) (nearH c B) μ x
    rw [neg_neg, Real.rpow_one, hvbs] at hle
    simp only [landauSiteWeight, one_mul] at hle
    exact hle.trans ((le_max_left _ _).trans hF)
  · have hle := le_landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-2)
      (fun i : Fin 4 × Fin 4 => Dfw (aC (nearT S Q n k j hj))
        (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) i.1 (nearH c B i.2)) q x
    have hgr := hle.trans ((le_max_right _ _).trans hF)
    rw [neg_neg, hvbs] at hgr
    simp only [landauSiteWeight, one_mul] at hgr
    rw [show (sp S.L S.k j) ^ (2 : ℝ) = sp S.L S.k j ^ 2 from by exact_mod_cast Real.rpow_natCast _ 2, hone] at hgr
    exact hgr

end RetainedSmallField
end CoreLean

end
