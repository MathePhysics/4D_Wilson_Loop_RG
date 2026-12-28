module

public import CoreLean.US8h
public import CoreLean.US11c

@[expose] public section

/-! # `lem:unit-second-entry`, US11d: the family of the terms of the current, its hypotheses discharged

The hypotheses of `jTerm_family` at a family `(𝒯_κ)` (sources in divergence form to data, exponent `0`, last radius `0`,
outputs vanishing off `□̃_0⁰`) on a family of local domains with `𝔔(□, 0) ⊆ 𝔔_X(□, 0)`: the bound of the outputs at
the second entry (`family_hwb`), the sums `Σ_{y₃}e^{-δd(x, y₃)/4} ≤ c_1(¼, δ)` at the points of the determining set
(`summation_fine`), and the unit maps at the bonds whose first end is in `□̃_0⁰` (given, as `jterm_unit_inputs`
provides them).
* `jterm_family_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

/-- **The family of the terms of the current** at a family `(𝒯_κ)` as in `family_hwb`. -/
theorem jterm_family_T {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hR2 : 2 * S.L ≤ (T).R) (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRL : 16 * (T).L ≤ (T).R) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM) (hM3 : 3 ≤ (T).mM)
    (hLT : 10 < (T).L ^ (T).mT)
    {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ccube cE γ : ℝ} {RX : ℕ} (hγ : 0 ≤ γ)
    (hFrame : FrameProviderD G hD ccube)
    (h𝔔X : ∀ q, 𝔔 q 0 ⊆ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0)
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ} {KT : J → Quad T N → E3 →L[ℂ] Dat} {CT' δT Cq K : ℝ}
    (hfT : IsWalkFamily G (divKind β) (dataKind T) 𝔔 CT' 0 δT ωT bT KT) (hlast : ∀ t, (ωT t).last.2 = 0)
    (hvanT : ∀ t Φ s (c : LBond (oldSeq S n)), LayerBump.initialFine (oldSeq S n) c ∉ enl (S := T) (ωT t).first.1 0 →
      KT t Φ s c = 0)
    (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hδ : 0 < δT) (hδ1 : δT ≤ 1)
    (hk : 3 * (Real.log (T).L / (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) ≤ δT / 4)
    (hr : ((T).toContSeq).r1 (1 / 4) δT ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hU : ∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ → ∀ c : Cc,
      LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
      ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
      ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    (hholo : ∀ t (U : Config N (SequenceAverages.N0 T))
      (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
        Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
        Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
      (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (ωT t).X (Quad.move U v) →
      ∀ c : Cc, LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0) :
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (Cj * CT') 0 (δT / 4) (fun t => (ωT t).double)
      (fun t => Cj * bT t) (fun t Φ => jTerm mw hmw hC (ωT t) (KT t) Φ) := by
  intro E0 Cj
  have hC1 : ∀ t, ∀ x ∈ SmallFieldBlocks.detB (T).toDomSeq,
      ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4)),
        Real.exp (-(1 / 4 * δT * (T).dF x y3.1)) ≤ ((T).toContSeq).c1 (1 / 4) δT := fun t x hx => by
    calc ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4)),
          Real.exp (-(1 / 4 * δT * (T).dF x y3.1))
        ≤ ∑ y3 : Bp T, Real.exp (-(1 / 4 * δT * (T).dF x y3.1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ z ∈ SmallFieldBlocks.detB (T).toDomSeq, Real.exp (-(1 / 4 * δT * (T).dF x z)) :=
          Finset.sum_coe_sort (SmallFieldBlocks.detB (T).toDomSeq) (fun z => Real.exp (-(1 / 4 * δT * (T).dF x z)))
      _ ≤ ((T).toContSeq).c1 (1 / 4) δT := (T).summation_fine (by norm_num) hδ hr hx
  have hKse : 0 ≤ cse T * γ := mul_nonneg (cse_nonneg T) hγ
  have hc1 := c1_pos T (α := 1 / 4) (δ := δT) (by norm_num) hδ
  have h := jTerm_family mw hmw hC hn hlev hR2 hRM hML hRL hRM1 hM3 β hfT hvanT hKse hCq hK hc1.le hδ hδ1 hk
    (fun t Φ hadm c' hc' => family_hwb (S := T) hRM1 hLT hM3 hβ0 hβ1 hγ hFrame h𝔔X hfT hlast t Φ hadm c' hc')
    hC1 hU hholo
  exact h

end WalkFamilies
end CoreLean

end
