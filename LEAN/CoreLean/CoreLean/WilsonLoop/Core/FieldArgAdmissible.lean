module

public import CoreLean.WilsonLoop.Core.StepMembers
public import CoreLean.WilsonLoop.Core.StepArgAdmissible
public import CoreLean.WilsonLoop.Core.RangedField

@[expose] public section

/-!
# The arguments of a step are admissible for the walks of the form `𝓗°(s)`

Core, `cor:step-argument-admissible`, for the walks of `prop:parameter-field`, by which the ranged potentials of the old terms and of the coupling weight are formed.

* `exists_field_admissible`: the quadruple of a representative with the bounds of a step's argument is admissible on the sets which are readable in the zone of the bounds.
-/

open Set

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps WalkFamilies LatticePaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **The quadruple of an argument of a step is admissible for the walks of the form `𝓗°(s)`** on every set which is readable in the zone `Y_♯`: the bounds of the argument
hold in the cubes which meet or touch `Y_♯`, on the support `W` of the walks. -/
theorem exists_field_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
      ∀ {rM : ℝ} {F : WalkNums} {S : SeqDom} {n : ℕ} {hj : n < S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
        {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {Q : PairSetting hG S} {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
        (O : StepObjs hG rM F hj hmw hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇),
      S.L = R₀.L → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT → (20 + 2 * F.RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      F.RW ≠ F.RX → ∀ {cG' : ℝ}, 0 < cG' → cG' ≤ F.cE → F.ccube ≤ 1 / 48 → 0 < γ → ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
      ∀ {Ysh : Set (Tor (ellT S.L S.mT))}, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh → ∀ {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mw F.RW ΩD W →
      ∀ {t n' γ₀ : ℝ}, ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
        2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + ‖(1 : ℂ)‖) * n' < cG' →
        16 * (S.L : ℝ) ^ 3 * (1 + ‖(1 : ℂ)‖) * γ₀ < γ →
      ∀ {j : ℕ} {x : RepArgs N (SequenceAverages.N0 (TT)) j}, x.IsBase G → x.LieForms G →
        IsStepArg hG S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W) (Ysh ∩ latSupport S W) βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      ∀ {X : Set (Site (SequenceAverages.N0 (TT)))}, IsReadable S Ysh X →
        WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) X x.quad := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro rM F S n hj mw hmw hC ΩD _ Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O hL hΩ hT hsz hm₁ hne cG' c0 c1 c2 hγ βd hββ hβd Ysh hY W hW t n' γ₀ n1 n2 n3 j x hb hl h X hX
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  have e : x.quad = Quad.mix (S := TT) x.U x.A x.K x.ψ x.second 1 := by
    have h1 := pt_mixW hG x.U (RepArgs.lieCQuad (T := TT) hG hle hb hl) 1
    have h2 := RepArgs.pt_quadCoord (T := TT) hG hle hb hl
    unfold RepArgs.quadCoord at h2
    rw [mixW_one] at h1
    exact h2.symm.trans h1
  rw [e]
  intro q r hq hr hqX
  -- the signs of the numbers
  have hsub : enl q 9 ⊆ RetainedSmallField.fineSet S (Ysh ∩ latSupport S W) := fun y hy =>
    ⟨hX.1 (hqX (tcube_mono _ q.1 _ (Nat.le_add_left 9 r) hy)), ef_mem_latSupport.2 (hW.enl_subset hq (Nat.zero_le _) hy)⟩
  obtain ⟨-, hn', hγ₀⟩ := argument_signs hG O.hD hj.le hsz hq hsub x.U x.A x.K x.ψ x.p h.plaq h.vector h.second
  have hz : (1 : ℝ) ≤ 1 + ‖(1 : ℂ)‖ := le_add_of_nonneg_right (norm_nonneg _)
  have n2' := (add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg (S.L : ℝ)) hz) hn')
    (2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t)).trans_lt n2
  have n3' := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (S.L : ℝ) ^ 3) hz) hγ₀).trans_lt n3
  have h1 := (H S n hL hj.le hΩ hT mw F.RW hmw hsz hm₁ hC O.hM O.hR O.hD F.ccube F.cE cG' cG' γ F.β βd F.RX c0 le_rfl c1 F.cE_le c2 hγ F.β_pos hββ hβd Ysh hY W hW
    x.U x.A x.K x.ψ x.p t n' γ₀ hb.U_mem hl.1 (fun μ ν y => hb.skew μ ν y) h.plaq h.current h.vector h.second n1 n2' n3').2 1 n2 n3
  have h2 := fun q' r' hq' hr' (h' : enl q' (r' + 9) ⊆ enl q (r + 9)) =>
    qGamXT_sub_qXT (G := G) (by have := F.hRW; omega) hne q' r' (h1 q' r' hq' hr' (h'.trans (hqX.trans hX.1)))
  refine admissible_QXT_eqOn G F.ccube F.cE F.RX γ F.β (Φ' := Quad.mix (S := TT) x.U x.A x.K x.ψ x.second 1) h2 ⟨fun _ _ => rfl, fun μ y hy hy' => ⟨rfl, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩ q r hq hr subset_rfl
  have hI := interior_inter_latSupport (hX.2 μ y (hqX hy) (hqX hy')) (hW.near_enl hq hr hy) (hW.near_enl hq hr hy')
  have key : ∀ a b c d q : Mat, q + (a - b) + (c - d) = a + c + q - (b + d) := fun a b c d q => by abel
  exact congrArg (mixMat 1) ((ite_eq_left hI).trans (key _ _ _ _ _)).symm

end CoreLean.WilsonLoop

end
