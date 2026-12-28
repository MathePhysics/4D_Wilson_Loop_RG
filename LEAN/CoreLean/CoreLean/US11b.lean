module

public import CoreLean.UnitFormIndex
public import CoreLean.MW2f1
public import CoreLean.US8e

@[expose] public section

/-! # `lem:unit-second-entry`, US11b: the unit maps at the terms of the current

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "with the symmetric bilinear map
`C̃^{(2)}(B, B')` of the quadratic map `C̃^{(2)}`, of a norm of at most `2C_um‖B‖_c‖B'‖_c` by Lemma `unit-maps`(i) and the
polarisation identity ... They are defined, holomorphic, and covariant as the terms `Δ^{(2)}_κ` there, the maps `q_c`
and `C̃^{(2)}` being so by Lemmata `unit-maps` and `unit-objects`."

At a quadruple admissible on the set `X(ω)` of a walk for a family of local domains whose sets `𝔔(□, 0)` are small on
`□̃⁹` (with `α + α₁ < c`), and at a bond `c ∈ 𝖼(𝒪)` whose bond `b₀(c)` has its first end in `□̃⁰` of the first cube `□`
of the walk, the index of `□` is `n` (`index_eq_of_enl0`), the box of `c` lies in `□̃⁴` (`box_of_lbc`), and the unit maps
at `Mⁿ(𝐔)` obey `‖(Lq_c)^{-1}‖ ≤ 2L³` and `‖C̃^{(2)}(B, B')(c)‖ ≤ 3C_b‖B‖_c‖B'‖_c` (`unit_bounds_small`,
`unit_ct2bil_small`) and are holomorphic along the moves (`moved_bond_analytic_small`).
* `jterm_unit_inputs`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **The unit maps at the terms of the current**: bounds and holomorphy. -/
theorem jterm_unit_inputs {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cq K : ℝ, 0 < c ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 4 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (ω : RWalk hD RW),
      (∀ Φ, Admissible hD RW 𝔔 ω.X Φ → ∀ c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n},
        LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 0 →
        ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c'.1‖ ≤ Cq ∧
        ∀ B B' : Form1 N (nn (hS S) S.mT S.k n), ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
          (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 (hS S)‖ ≤
          K * normC (RetainedUnit.cm (hS S) S.mT S.k n c'.1) (hS S) c'.1.1 B *
            normC (RetainedUnit.cm (hS S) S.mT S.k n c'.1) (hS S) c'.1.1 B') ∧
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) {W : Type} [NormedAddCommGroup W]
        [NormedSpace ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
        Admissible hD RW 𝔔 ω.X (Quad.move U v) →
        ∀ c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n},
        LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c'.1) 0 ∧
        ∀ B X : Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ (fun w =>
          Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) B X
            (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 (hS S)) 0) := by
  obtain ⟨c₁, Cb, hc₁, hCb, hUB⟩ := unit_bounds_small G hGc hN h hh h28
  obtain ⟨c₂, Cb', hc₂, hCb', hCT⟩ := unit_ct2bil_small G hGc hN h hh h28
  obtain ⟨c₃, hc₃, hMB⟩ := RetainedUnit.moved_bond_analytic_small G hGc hN h hh 1 one_pos
  refine ⟨min c₁ (min c₂ c₃), 2 * Lr h ^ 3, 3 * Cb', lt_min hc₁ (lt_min hc₂ hc₃),
    by have := Lr_pos h; positivity, by positivity, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR4 RW 𝔔 h𝔔 ω
  subst hSh
  have hq0 : (toDomainsDirichlet _ hM hR hD).InD ω.first.1 := (ω.mem _ ω.first_mem).1
  have hX9 : enl (S := walkSeq S n mw hmw hC) ω.first.1 (0 + 9) ⊆ ω.X := RWalk.enl_sub_X ω ω.first_mem (by omega)
  -- the data at a bond `c'` of the first cube
  have key : ∀ (Φ : Quad (walkSeq S n mw hmw hC) N), Φ ∈ QSmall G (min c₁ (min c₂ c₃)) 9 ω.first.1 →
      ∀ c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n},
      LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 0 →
      ∃ α α₁ : ℝ, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < min c₁ (min c₂ c₃) ∧ ∃ U0 B,
        (∀ μ x, x ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 9 → x + unit _ μ ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 9 → Φ.U μ x = AverageHolo.moveC U0 B μ x) ∧
        SmallWith G (walkSeq S n mw hmw hC) n (enl (S := walkSeq S n mw hmw hC) ω.first.1 9) U0 B α α₁ ∧
        boxR S n c'.1 ⊆ enl (S := walkSeq S n mw hmw hC) ω.first.1 9 := by
    intro Φ hΦ c' hx0
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := hΦ
    have hqn := index_eq_of_enl0 S hn mw hmw hC hD hR4 ω.first.1 hq0 (lbc hn c') (fromBO_lbOf hn _) hx0
    rw [hqn] at hSW
    exact ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW,
      (box_of_lbc mw hmw hC hn hlev hD hR2 hRM hML hq0 c' hx0).trans (CoreLean.WalkFamilies.enl_mono _ (by norm_num))⟩
  refine ⟨fun Φ hadm c' hx0 => ?_, fun U v W _ _ φ hadm c' hx0 => ?_⟩
  · obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ :=
      key Φ (h𝔔 _ (hadm _ 0 hq0 (Nat.zero_le _) hX9)) c' hx0
    refine ⟨(hUB (walkSeq S n mw hmw hC) rfl hlev hn hα hα₁ (hαc.trans_le (min_le_left _ _)) hSW Φ.U hUB0
      (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 hbox).1, fun B B' => ?_⟩
    exact hCT (walkSeq S n mw hmw hC) rfl hlev hn hα hα₁
      (hαc.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hSW Φ.U hUB0
      (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 hbox B B'
  · obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ :=
      key (Quad.move U v) (h𝔔 _ (hadm _ 0 hq0 (Nat.zero_le _) hX9)) c' hx0
    have hP : ∀ μ z, AnalyticAt ℂ (fun w : W => (((Quad.move U (v + φ w)).U μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) 0 := fun μ z => by
      have h1 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
      exact (move_val_analyticAt U v μ z).comp_of_eq h1 (by simp)
    have hP0 : ∀ μ x, x ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 9 → x + unit _ μ ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 9 →
        (Quad.move U (v + φ 0)).U μ x = AverageHolo.moveC U0 B μ x := fun μ x h1 h2 => by
      rw [map_zero, add_zero]
      exact hUB0 μ x h1 h2
    have hres := hMB (walkSeq S n mw hmw hC) rfl hlev (n := n) hn.le hα hα₁
      (hαc.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hSW
      (fun w => (Quad.move U (v + φ w)).U) 0 hP hP0 (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 hbox
    exact ⟨hres.2.1, fun B X => hres.2.2.1 (fun _ => B) (fun _ => X) analyticAt_const analyticAt_const⟩

end WalkFamilies
end CoreLean

end
