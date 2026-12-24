module

public import CoreLean.LAClaimBg

@[expose] public section

/-! # The conditions on the field for finitely many constants

The numbers `η` and `ε^f` of the clauses of `prop:localised-action`, and the values of a restricted pair.
* `exists_eta`, `exists_stepField_finset`.
* `restrictPairTo_fst_mem`, `restrictPairTo_snd_mem`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

theorem exists_eta (C C' : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ C * η ≤ 1 / 2 ∧ C' * (3 * η) ≤ 1 / 2 ∧ 6 * η < c := by
  have ev : ∀ {f : ℝ → ℝ} {t : ℝ}, Continuous f → f 0 < t → ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < t := fun hf h =>
    (hf.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, h1, h2, h3, h4⟩ := ((ev (f := fun η => C * η) (t := 1 / 2) (by fun_prop) (by simp)).and
    ((ev (f := fun η => C' * (3 * η)) (t := 1 / 2) (by fun_prop) (by simp)).and
    ((ev (f := fun η => 6 * η) (t := c) (by fun_prop) (by simpa using hc)).and self_mem_nhdsWithin))).exists
  exact ⟨η, h4, h1.le, h2.le, h3⟩

theorem exists_stepField_finset (θ C₁₉ κp Cbc : ℝ) {c₁₂ η r : ℝ} (hc₁₂ : 0 < c₁₂) (hη : 0 < η) (hr : 0 < r)
    (Cbs : Finset ℝ) : ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ εf₀ → ∀ C ∈ Cbs,
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM θ c₁₂ C₁₉ κp Cbc C η r x := by
  induction Cbs using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x _ _ C hC => absurd hC (Finset.notMem_empty C)⟩
  | insert a s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    obtain ⟨ε', hε', h'⟩ := exists_stepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM θ C₁₉ κp Cbc a hc₁₂ hη hr
    refine ⟨min ε ε', lt_min hε hε', fun x h0 hx C hC => ?_⟩
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact h' x h0 (hx.trans (min_le_right _ _))
    · exact h x h0 (hx.trans (min_le_left _ _)) C hC

variable {G}

theorem restrictPairTo_fst_mem {S : SeqDom} {Z Y : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S Z}
    (h : ∀ b, q.1 b ∈ G.carrier) (b) : (restrictPairTo S Z Y q).1 b ∈ G.carrier := by
  show pairConfig S q b.val.1 b.val.2 ∈ G.carrier
  unfold pairConfig supportedConfigValue
  split_ifs with hb
  · exact h _
  · exact G.carrier.one_mem

omit [NeZero N] in
theorem restrictPairTo_snd_mem {S : SeqDom} {Z Y : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S Z} {M : Set Mat}
    (h0 : (0 : Mat) ∈ M) (h : ∀ b, q.2 b ∈ M) (b) : (restrictPairTo S Z Y q).2 b ∈ M := by
  show formValue S Z q.2 b.val.1 b.val.2 ∈ M
  unfold formValue
  split_ifs with hb
  · exact h _
  · exact h0

end RetainedUnit
end CoreLean

end
