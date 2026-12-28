module

public import CoreLean.WilsonLoop.Core.RepQuadruple
public import CoreLean.StepActInt
public import CoreLean.AA6c
public import CoreLean.WilsonLoop.Core.PairMoves

@[expose] public section

/-!
# The quadruple of a pair of a step's argument is admissible

Core, `cor:step-argument-admissible`, from `lem:argument-admissible`(ii).

* `IsStepArg`: the forms `U`, `A'`, `K`, `ψ`, `p` of a pair satisfy the bounds of a step's argument on a set, with the numbers `t`, `n'`, `γ₀`.
* `exists_stepArg_admissible`: the quadruples `q_z` of such a pair, `|z| ≤ B`, are admissible on the sets whose bonds are interior bonds of the set.
-/

open Set

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps WalkFamilies LatticePaths

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **The bounds of a pair of a step's argument** in the units `a(x)` of the layers: the gauge field `U` is regular with the constant `t` on `Yt`, the form `A'` and its
gradient at the plaquettes of `Ys` are at most `n'` on `Ys`, and the five numbers of the second entry are at most `γ₀` on `Ys`. The set `Yt` is `Ys` with a margin: the
gauge field is given in a neighbourhood of the domain of the pair, the forms on the domain only. -/
structure IsStepArg {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (Yt Ys : Set (Tor (ellT S.L S.mT))) (βd t n' γ₀ : ℝ) (U : Config N (SequenceAverages.N0 S))
    (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : Prop where
  plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2
  current : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ x →
    vectorBlockSpacing S x ^ 3 * ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ ≤ t
  vector : FormBoundOn S (RetainedSmallField.fineSet S Ys) U A' n'
  second : LocalSizeAt Ys U βd γ₀ K ψ p

theorem IsStepArg.mono {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Yt Ys Yt' Ys' : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (h : IsStepArg hG S Yt Ys βd t n' γ₀ U A' K ψ p) (hβ : 0 ≤ βd) (h1 : Yt' ⊆ Yt) (h2 : Ys' ⊆ Ys) : IsStepArg hG S Yt' Ys' βd t n' γ₀ U A' K ψ p :=
  ⟨fun μ ν x hμ hx => h.plaq μ ν x hμ (RetainedSmallField.plaqIn_mono S (preimage_mono h1) hx), fun μ x hx => h.current μ x (WalkFamilies.isInteriorBond_mono (preimage_mono h1) hx),
    h.vector.mono (preimage_mono h2) le_rfl, LocalSizeAt.mono h2 hβ h.second⟩

/-- The quadruple over `U` with the coordinates of `q_z`. -/
theorem pt_mixW {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} (U : Config N (SequenceAverages.N0 T)) {A' : Form1 N (SequenceAverages.N0 T)}
    {K : Form2 N (SequenceAverages.N0 T)} {ψ : Form0 N (SequenceAverages.N0 T)} {p : Form1 N (SequenceAverages.N0 T)} (h : LieCQuad (S := T) G (A', K, ψ, p)) (z : ℂ) :
    WalkFamilies.pt hG U (mixW hG z (projQC hG (A', K, ψ, p))) = Quad.mix (S := T) U A' K ψ p z := by
  have e1 : liftQ hG (projQC hG (A', K, ψ, p)) = (A', K, ψ, p) := liftQ_projQ hG h
  have e2 : liftQ hG (stW hG (projQC hG (A', K, ψ, p))) = starQ (A', K, ψ, p) := by
    unfold stW
    rw [e1]
    exact liftQ_projQ hG (lieCQuad_starQ h)
  have e3 : ∀ X : Mat, (1 / 2 : ℂ) • (X + Xᴴ) + (z / 2) • (X - Xᴴ) = mixMat z X := fun X => by
    unfold mixMat
    rw [smul_smul, show Complex.I * z * (1 / (2 * Complex.I)) = z / 2 by field_simp]
  unfold WalkFamilies.pt mixW Quad.mix
  rw [map_add, map_smul, map_smul, map_add, map_sub, e1, e2]
  refine congrArg (Quad.move U) (Prod.ext (funext fun μ => funext fun x => e3 _) (Prod.ext (funext fun μ => funext fun ν => funext fun x => e3 _)
    (Prod.ext (funext fun x => e3 _) (funext fun μ => funext fun x => e3 _))))

/-- **`cor:step-argument-admissible`**. -/
theorem exists_stepArg_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
      ∀ {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
        {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD),
      S.L = R₀.L → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
      ∀ {Ysh : Set (Tor (ellT S.L S.mT))}, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh → ∀ {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mw F.RW ΩD W →
      ∀ {j : ℕ} {x : RepArgs N (SequenceAverages.N0 (TT)) j}, x.IsBase G → x.LieForms G → ∀ {t n' γ₀ : ℝ},
        IsStepArg hG S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W) (Ysh ∩ latSupport S W) βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
      ∀ z : ℂ, 2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + ‖z‖) * n' < F.cGam' →
        16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * γ₀ < γ →
      ∀ {X : Set (Site (SequenceAverages.N0 (TT)))}, X ⊆ RetainedSmallField.fineSet S Ysh →
        (∀ μ y, y ∈ X → y + unit _ μ ∈ X → IsInteriorBond S (RetainedSmallField.fineSet S Ysh) μ y) →
        WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) X (WalkFamilies.pt hG x.U (mixW hG z (x.quadCoord hG))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro rM F S n hj mw hmw hC γ CD ΩD _ A hL hΩ hT hm₁ c0 c1 c2 c3 c4 hγ hβ βd hββ hβd Ysh hY W hW j x hb hl t n' γ₀ h n1 z n2 n3 X hX hXi
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  have e : WalkFamilies.pt hG x.U (mixW hG z (x.quadCoord hG)) = Quad.mix (S := TT) x.U x.A x.K x.ψ x.second z :=
    pt_mixW hG x.U (RepArgs.lieCQuad hG hle hb hl) z
  rw [e]
  intro q r hq hr hqX
  -- the signs of the numbers
  have hsub : enl q 9 ⊆ RetainedSmallField.fineSet S (Ysh ∩ latSupport S W) := fun y hy =>
    ⟨hX (hqX (tcube_mono _ q.1 _ (Nat.le_add_left 9 r) hy)), ef_mem_latSupport.2 (hW.enl_subset hq (Nat.zero_le _) hy)⟩
  obtain ⟨-, hn', hγ₀⟩ := argument_signs hG A.hD (Nat.lt_of_succ_le hj) A.size hq hsub x.U x.A x.K x.ψ x.p h.plaq h.vector h.second
  have hz : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have n2' := (add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg (S.L : ℝ)) hz) hn')
    (2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t)).trans_lt n2
  have n3' := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (S.L : ℝ) ^ 3) hz) hγ₀).trans_lt n3
  have h1 := (H S n hL (Nat.lt_of_succ_le hj) hΩ hT mw F.RW hmw A.size hm₁ hC A.hM A.hR A.hD F.ccube F.cE F.cGam F.cGam' γ F.β βd F.RX c0 c1 c2 c3 c4 hγ hβ hββ hβd Ysh hY W hW
    x.U x.A x.K x.ψ x.p t n' γ₀ hb.U_mem hl.1 (fun μ ν y => hb.skew μ ν y) h.plaq h.current h.vector h.second n1 n2' n3').2 z n2 n3
  refine (A.loc.1 q r _ _ ?_).1 (h1 q r hq hr (hqX.trans hX))
  refine ⟨fun _ _ => rfl, fun μ y hy hy' => ⟨rfl, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hI := interior_inter_latSupport (hXi μ y (hqX hy) (hqX hy')) (hW.near_enl hq hr hy) (hW.near_enl hq hr hy')
  refine congrArg (mixMat z) ((ite_eq_left hI).trans ?_)
  have key : ∀ a b c d q : Mat, q + (a - b) + (c - d) = a + c + q - (b + d) := fun a b c d q => by abel
  exact key _ _ _ _ _

end CoreLean.WilsonLoop

end
