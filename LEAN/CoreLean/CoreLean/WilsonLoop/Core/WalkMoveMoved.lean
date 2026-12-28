module

public import CoreLean.WilsonLoop.Core.LocalisedMoved
public import CoreLean.WilsonLoop.Core.WalkSupports
public import CoreLean.WilsonLoop.Core.WalkMovePair

/-!
# The move from the configuration of a walk to that at a complex configuration

Core, `lem:component-weight`(iv), proof, "The three moves", the move (2): from the quadruple of `U_ι(U)` to that of `e^{ia₀ℋ}U_ι(U)`, where
`U_ι(e^{iZ}U) = (e^{ia₀ℋ}U_ι(U))^w`. The plaquettes and the current of `U_ι(U)` are small in the unit `a_n` only at the sites far from the complement of the support, where
the localised sequence has the spacing `a_n`. The bounds of the walks use them only near the cubes of the walk, so that the neighbourhood is formed with cubes of a
smaller side (`exists_walkMove_form_reblock`): the walk sequence does not depend on the side of the cubes of the sequence.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages LatticePaths
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WalkFamilies

/-- **The move along a small form, with a neighbourhood of smaller cubes**: `exists_walkMove_form` with the cubes of side `L^{m'}a_n`, `m' ≤ m_M`. -/
theorem exists_walkMove_form_reblock (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Mat)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (m' mw RW : ℕ) (_ : m' ≤ S.mM) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ m' → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw) (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
    ∀ (Y : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ m') n) Y →
      RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ m') n) Y) ⊆ S.toDomSeq.Ω n →
    ∀ (Wₛ : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD Wₛ →
    ∀ (Z : Set (Site (SequenceAverages.N0 S))), RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ) ⊆ Z → Z ⊆ RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ m') n) Y ∩ latSupport S Wₛ) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) (b ρ : ℝ), 0 ≤ b → 0 < ρ →
      (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lieC) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ m') n) Y ∩ latSupport S Wₛ)) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ b * (a0 S / sp S.L S.k n) ^ 2) →
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ m') n) Y ∩ latSupport S Wₛ)) μ x →
        sp S.L S.k n ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ b) →
      (∀ x ∈ Z, ∀ μ, sp S.L S.k n * ‖H μ x‖ ≤ ρ) →
      (∀ x ∈ Z, ∀ μ ν, sp S.L S.k n ^ 2 * ‖Dfw (PairConcrete.aC S) U ν (H μ) x‖ ≤ ρ) →
      (∀ μ x, IsInteriorBond S Z μ x →
        sp S.L S.k n ^ 3 * ‖Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U H) μ x‖ ≤ ρ) →
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * b) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * b) ≤ cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * b ≤ γ → b ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → ρ < c →
    IsLocalDomains G (QGamXT (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) →
    ∀ X ⊆ RetainedSmallField.fineSet S Y, (∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond S Z μ x) →
      Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0,
        current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩ : Quad (walkSeq S n mw hmw hC) N) ∧
      WalkMove (S := walkSeq S n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0, current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩
        (2 / (c / ρ)) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_form G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hn hΩ hmT m' mw RW hm' hmw hsz h126 hC hM hR ΩD hD hWD ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 Y hY hYΩ Wₛ hWs Z hYZ hsub U H b ρ hb hρ
    hU hH hP hJ hHv hHd hDD n1 n2 n3 hb48 c hc hρc hloc X hXY hXi
  have hmw' : mw ≤ m' := (Nat.pow_le_pow_iff_right (Nat.lt_of_lt_of_le (by norm_num) S.three_le_L)).1
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) S.Lpos)).trans hsz)
  let T : SeqDom := retainedBaseReblock S m' hm' (retained_base_cells hm')
  let W₀ : SeqDom := walkSeq S n mw hmw hC
  -- the walk sequence of `T` differs from that of `S` in the form of the number `R` only
  let W (r : ℕ) (h1 : 1 ≤ r) (hs : ∀ j, 1 ≤ j → j < W₀.k → (W₀.Ω j)ᶜ.Nonempty → (W₀.Ω (j + 1)).Nonempty →
      ((r * W₀.L ^ W₀.mM : ℕ) : ℝ) * sp W₀.L W₀.k j < setDist (W₀.Ω j)ᶜ (W₀.Ω (j + 1))) : SeqDom := { W₀ with R := r, one_le_R := h1, sep := hs }
  have key : ∀ ρ' h1 hs, ρ' = (walkSeq T n mw hmw' hC).R → ∀ (hM' : 12 ≤ (W ρ' h1 hs).L ^ (W ρ' h1 hs).mM) (hR' : 12 * (W ρ' h1 hs).L ≤ (W ρ' h1 hs).R)
      (hD' : GridDirichlet (W ρ' h1 hs) hM' hR' ΩD),
      IsLocalDomains G (QGamXT (S := W ρ' h1 hs) (hM := hM') (hR := hR') (N := N) G ccube cE RX cGam RW n cGam' γ β) →
      Admissible hD' RW (QGamXT (S := W ρ' h1 hs) (hM := hM') (hR := hR') (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0,
        current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩ : Quad (W ρ' h1 hs) N) ∧
      WalkMove (S := W ρ' h1 hs) hD' RW hG (QGamXT (S := W ρ' h1 hs) (hM := hM') (hR := hR') (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0, current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩
        (2 / (c / ρ)) := by
    rintro _ h1 hs rfl hM' hR' hD' hl
    haveI : Fact (T.IsWide ΩD) := hWD
    exact HW T n hSL hn hΩ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos hm')).trans_lt hmT) mw RW hmw' hsz h126 hC hM' hR' hD' ccube cE cGam cGam' γ β RX
      hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 Y hY hYΩ Wₛ ⟨hWs.1, hWs.2⟩ Z hYZ hsub U H b ρ hb hρ hU hH hP hJ hHv hHd hDD n1 n2 n3 hb48 c hc hρc hl X hXY hXi
  refine key _ W₀.one_le_R W₀.sep ?_ hM hR hD hloc
  change S.R * S.L ^ (S.mM - mw) = S.R * S.L ^ (S.mM - m') * S.L ^ (m' - mw)
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- **The move to a complex pair, with a neighbourhood of smaller cubes**: `exists_walkMove_pair` with the cubes of side `L^{m'}a_n`, `m' ≤ m_M`. -/
theorem exists_walkMove_pair_reblock (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Mat)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (m' mw RW : ℕ) (_ : m' ≤ S.mM) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ m' → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw) (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
    ∀ (Y : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ m') n) Y →
    ∀ (Wₛ : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD Wₛ →
    let Yt := tilde S (gridSide S (S.L ^ m') n) Y ∩ latSupport S Wₛ
    ∀ (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
      (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (t n' γ₀ : ℝ), 0 ≤ t → 0 ≤ n' → 0 ≤ γ₀ → 0 < t + n' + γ₀ →
      (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ t * (a0 S / vectorBlockSpacing S x) ^ 2) →
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ x → vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
      (∀ x ∈ RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ), vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n') →
      LocalSizeAt Yt U βd γ₀ K ψ p →
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ cGam' / 2 →
    ∀ c : ℝ, c = min cGam' γ / (64 * (S.L : ℝ) ^ 3) → t + n' + γ₀ < c →
    ∀ X ⊆ RetainedSmallField.fineSet S Y, (∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond S (RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ)) μ x) →
      Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
        pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ : Quad (walkSeq S n mw hmw hC) N) ∧
      WalkMove (S := walkSeq S n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
          pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ (2 / (c / (t + n' + γ₀))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_pair G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hn hΩ hmT m' mw RW hm' hmw hsz h126 hC hM hR ΩD hD hWD ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβd Y hY Wₛ hWs Yt U A' K ψ p t n' γ₀
    ht hn' hγ₀ hpos hU hA hK hψ hp hKa hP hJ hb hLS n1 n2 c hc hlt X hXY hXi
  have hmw' : mw ≤ m' := (Nat.pow_le_pow_iff_right (Nat.lt_of_lt_of_le (by norm_num) S.three_le_L)).1
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) S.Lpos)).trans hsz)
  let T : SeqDom := retainedBaseReblock S m' hm' (retained_base_cells hm')
  let W₀ : SeqDom := walkSeq S n mw hmw hC
  let W (r : ℕ) (h1 : 1 ≤ r) (hs : ∀ j, 1 ≤ j → j < W₀.k → (W₀.Ω j)ᶜ.Nonempty → (W₀.Ω (j + 1)).Nonempty →
      ((r * W₀.L ^ W₀.mM : ℕ) : ℝ) * sp W₀.L W₀.k j < setDist (W₀.Ω j)ᶜ (W₀.Ω (j + 1))) : SeqDom := { W₀ with R := r, one_le_R := h1, sep := hs }
  have key : ∀ ρ' h1 hs, ρ' = (walkSeq T n mw hmw' hC).R → ∀ (hM' : 12 ≤ (W ρ' h1 hs).L ^ (W ρ' h1 hs).mM) (hR' : 12 * (W ρ' h1 hs).L ≤ (W ρ' h1 hs).R)
      (hD' : GridDirichlet (W ρ' h1 hs) hM' hR' ΩD),
      Admissible hD' RW (QGamXT (S := W ρ' h1 hs) (hM := hM') (hR := hR') (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
        pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ : Quad (W ρ' h1 hs) N) ∧
      WalkMove (S := W ρ' h1 hs) hD' RW hG (QGamXT (S := W ρ' h1 hs) (hM := hM') (hR := hR') (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
          pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ (2 / (c / (t + n' + γ₀))) := by
    rintro _ h1 hs rfl hM' hR' hD'
    haveI : Fact (T.IsWide ΩD) := hWD
    exact HW T n hSL hn hΩ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos hm')).trans_lt hmT) mw RW hmw' hsz h126 hC hM' hR' hD' ccube cE cGam cGam' γ β βd RX
      hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβd Y hY Wₛ ⟨hWs.1, hWs.2⟩ U A' K ψ p t n' γ₀ ht hn' hγ₀ hpos hU hA hK hψ hp hKa hP hJ hb hLS n1 n2 c hc hlt X hXY hXi
  refine key _ W₀.one_le_R W₀.sep ?_ hM hR hD
  change S.R * S.L ^ (S.mM - mw) = S.R * S.L ^ (S.mM - m') * S.L ^ (m' - mw)
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

end WalkFamilies

namespace WilsonLoop

open Blocks DomainSeq WalkFamilies CubeGrid

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The move (2)** (see the module documentation). `Y` is a union of cubes of `π_n`, and `N` is a set of cubes which contains every site within the side of a cube
of `Y`; the numbers are those of `exists_stayMove`, with one more factor `L` in the block size. -/
theorem exists_movedMove [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ C₁ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ → eMc + 6 ≤ e →
    ∀ (hg : e + n ≤ S.mT + S.k) {Y W : Finset (Site S.size)}, (S.grid (e + n) hg).IsUnion Y → (S.grid (e + n) hg).IsUnion W →
      (∀ y ∈ Y, ∀ z ∉ W, S.L ^ (e + n) ≤ dinf y z) → W ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₀ → SupportField.restrict W F ∈ regularFields D W P.hG α →
      (∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    ∃ 𝒜 w, IsMovedMinimiser D P W n hn F c₀ C₀ 𝒜 w ∧
    let T := D.toSeqDom
    10 * T.L ^ T.mM < T.L ^ T.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq T n).mM), (20 + 2 * RW) * T.L * T.L ^ mw ≤ T.L ^ (e - 1) → 6 * T.L * (21 * T.L) * T.L ^ m₁ ≤ T.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq T n) mw) (hM : 12 ≤ (walkSeq T n mw hmw hC).L ^ (walkSeq T n mw hmw hC).mM)
      (hR : 12 * (walkSeq T n mw hmw hC).L ≤ (walkSeq T n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq T n mw hmw hC).L (walkSeq T n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq T n mw hmw hC) hM hR ΩD) [Fact (T.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
    IsLocalDomains G (QGamXT (S := walkSeq T n mw hmw hC) (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) →
      ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * (C₁ * α)) ≤ c5' →
      2 * (T.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * (C₁ * α)) ≤ cGam' / 2 →
      64 * (T.L : ℝ) ^ 6 * (C₁ * α) ≤ γ → C₁ * α ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (cGam' / (8 * (T.L : ℝ) ^ 4)) (γ / (64 * (T.L : ℝ) ^ 6 * (1 + 2560 * N)))) →
    ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c₀ → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
      C₀ * t < c →
    ∀ X ⊆ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)),
    let V : Config N (SequenceAverages.N0 T) :=
      ((D.transportedMinimiser P W n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast D.size_eq_N0
    let V' : Config N (SequenceAverages.N0 T) := AverageHolo.moveC V (PairConcrete.aC T • 𝒜 Z)
    WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      (⟨V', 0, 0, current (PairConcrete.aC T) hG V'⟩ : Quad (walkSeq T n mw hmw hC) N) ∧
    WalkMove (S := walkSeq T n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      ⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩ ⟨V', 0, 0, current (PairConcrete.aC T) hG V'⟩ (2 / (c / (C₀ * t))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_form_reblock (N := N) G hG G.isClosed_mats G.isConnected_carrier (SeqDom.torus L hLo (by omega)) hL28
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := exists_localised_moved hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, hc₀, hC₀, hC₁, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, C₁, hc₀, hC₀, hC₁, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ heMe hg Y W hY hW hdist hWΩ F α hα hαc hFr hFax
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right S.L_pos h
  obtain ⟨𝒜, w, hAw, hXreg, hdeep⟩ := HL hSL D P hPr hPe hPt hPM hPa₀ hPa₁ (by omega) heM₁ hn hΩ
    (fun hg' => hW.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hWΩ hα hαc hFr.1 hFax
  refine ⟨𝒜, w, hAw, ?_⟩
  intro T hmT mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hloc n1 n2 n3 n4 c hc Z hZ t ht htc hZn hCc X hXY V V'
  -- the neighbourhood of `Y` which consists of the cubes of side `s = L^{e-1+n}`
  have hg₁ : e - 1 + n ≤ S.mT + S.k := by omega
  set s : ℕ := S.L ^ (e - 1 + n)
  have hside : (S.grid (e - 1 + n) hg₁).side = s := rfl
  have h3s : 3 * s ≤ S.L ^ (e + n) := by
    rw [show e + n = e - 1 + n + 1 by omega, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3L
  set d : ℕ := (2 * S.L ^ (P.eMc + 2) + 2) * S.L ^ (n + 1) with hd
  have hds : d + 2 ≤ s := by
    have h1 : 2 * S.L ^ (P.eMc + 2) + 2 ≤ S.L ^ (P.eMc + 3) := by
      have h2 : 3 * S.L ^ (P.eMc + 2) ≤ S.L ^ (P.eMc + 3) := by rw [pow_succ S.L (P.eMc + 2), mul_comm]; exact Nat.mul_le_mul_left _ h3L
      have h4 : S.L ^ 1 ≤ S.L ^ (P.eMc + 2) := hple (by omega)
      rw [pow_one] at h4
      omega
    have h2 : d ≤ S.L ^ (P.eMc + n + 4) := (Nat.mul_le_mul_right _ h1).trans_eq (by rw [← pow_add]; congr 1; omega)
    have h3 : 3 * S.L ^ (P.eMc + n + 4) ≤ S.L ^ (P.eMc + n + 5) := by rw [pow_succ S.L (P.eMc + n + 4), mul_comm]; exact Nat.mul_le_mul_left _ h3L
    have h4 : 1 ≤ S.L ^ (P.eMc + n + 4) := pow_pos S.L_pos _
    have h5 : S.L ^ (P.eMc + n + 5) ≤ s := hple (by omega)
    omega
  have hY₁ : (S.grid (e - 1 + n) hg₁).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  set C := (S.grid (e - 1 + n) hg₁).inner Y with hCdef
  have hCY : (S.grid (e - 1 + n) hg₁).unionSites C = Y := isUnion_iff.1 hY₁
  set W₁ : Finset (Site S.size) := (S.grid (e - 1 + n) hg₁).unionSites (Cubes.enlarge C) with hW₁
  have hside₁ : gridSide T (T.L ^ (e - 1)) n = sp S.L S.k (e - 1 + n) := D.gridSide_toSeqDom_pow (e - 1) n
  have hYW₁ : RetainedSmallField.fineSet T (tilde T (gridSide T (T.L ^ (e - 1)) n) (S.toTorus Y)) = Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)) := by
    rw [hside₁, ← hCY]; exact D.fineSet_tilde_toTorus hg₁ C
  have hYf : RetainedSmallField.fineSet T (S.toTorus Y) = Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)) := D.ef_preimage_toTorus Y
  -- the sites of the neighbourhood are far from the complement of `N`
  have hfar : ∀ x ∈ W₁, ∀ z ∉ W, d ≤ dinf x z := fun x hx z hz => by
    obtain ⟨i, hi, hix⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hx)
    have h1 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.Near.symm (r := 1) hix)
    have h2 := hdist _ (mem_inner.1 hi (centre_mem_sites i)) z hz
    have h3 := dinf_triangle ((S.grid (e - 1 + n) hg₁).centre i) x z
    rw [dinf_comm] at h3
    rw [hside] at h1
    rw [dinf_comm x] at h1
    rw [dinf_comm z] at h3
    omega
  have hW₁W : W₁ ⊆ W := fun x hx => by
    by_contra h
    have h1 := hfar x hx x h
    rw [dinf_self] at h1
    have h2 : 0 < d := Nat.mul_pos (by omega) (pow_pos S.L_pos _)
    omega
  -- the sites within two steps of `Y`
  let Z₁ : Set (Site (SequenceAverages.N0 T)) := Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))
  have hY2 : ∀ y ∈ Y, ∀ x : Site S.size, dinf y x ≤ 2 → x.cast D.size_eq_N0 ∈ Z₁ := fun y hy x hx => ⟨x, by
    by_contra h
    have h6 := (S.grid (e - 1 + n) hg₁).distGE_unionSites (r := 1) (X := C) (Y := (Cubes.enlarge C)ᶜ)
      (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y (hCY.symm ▸ hy) x
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => h (mem_unionSites.2 h7)))
    rw [one_mul, hside] at h6
    omega, rfl⟩
  have hunit : ∀ (x : Site S.size) (μ : Fin 4), dinf x (x + unit _ μ) ≤ 1 ∧ dinf x (x - unit _ μ) ≤ 1 := fun x μ => by
    have h1 : ∀ y : Site S.size, dinf y (y + unit _ μ) ≤ 1 := fun y => by simpa only [one_smul] using RetainedSmallField.dinf_add_nsmul_unit_le y 1 μ
    refine ⟨h1 x, ?_⟩
    have h2 := h1 (x - unit _ μ)
    rwa [sub_add_cancel, dinf_comm] at h2
  have hXi : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond T Z₁ μ x := fun μ x' hx' hx'' => by
    obtain ⟨x, hx, rfl⟩ := hXY hx'
    have c1 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 + unit _ ν = (y + unit _ ν).cast D.size_eq_N0 := fun y ν => (Site.cast_add_unit _ y ν).symm
    have c2 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 - unit _ ν = (y - unit _ ν).cast D.size_eq_N0 := fun y ν => by
      rw [sub_eq_iff_eq_add, c1, sub_add_cancel]
    have d0 : dinf x x ≤ 2 := by rw [dinf_self]; omega
    have d1 : ∀ ν, dinf x (x + unit _ ν) ≤ 2 := fun ν => (hunit x ν).1.trans (by omega)
    have d2 : ∀ ν, dinf x (x - unit _ ν) ≤ 2 := fun ν => (hunit x ν).2.trans (by omega)
    have d3 : ∀ ν ρ, dinf x (x + unit _ ν + unit _ ρ) ≤ 2 := fun ν ρ => (dinf_triangle _ (x + unit _ ν) _).trans (Nat.add_le_add (hunit x ν).1 (hunit _ ρ).1)
    have d4 : ∀ ν ρ, dinf x (x - unit _ ν + unit _ ρ) ≤ 2 := fun ν ρ => (dinf_triangle _ (x - unit _ ν) _).trans (Nat.add_le_add (hunit x ν).2 (hunit _ ρ).1)
    refine ⟨⟨hY2 x hx x d0, by rw [c1]; exact hY2 x hx _ (d1 μ)⟩, fun ν _ => ⟨⟨hY2 x hx x d0, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩⟩
    · rw [c1]; exact hY2 x hx _ (d1 μ)
    · rw [c1]; exact hY2 x hx _ (d1 ν)
    · rw [c1, c1]; exact hY2 x hx _ (d3 μ ν)
    · rw [c2]; exact hY2 x hx _ (d2 ν)
    · rw [c2, c1]; exact hY2 x hx _ (d4 ν μ)
    · rw [c2, c1, sub_add_cancel]; exact hY2 x hx x d0
    · rw [c2, c1, c1, show x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ by abel]; exact hY2 x hx _ (d1 μ)
  -- the minimal configuration is regular in the unit `a_n` on the neighbourhood
  have hBd : RetainedBaseFieldBounds (S := (D.boundarySeq P W n hn).toSeqDom) hG (Site.cast (D.boundarySeq P W n hn).size_eq_N0 '' (W : Set (Site S.size))) V (C₁ * α) := by
    have h1 := ((supportedRegularField_toSupported_iff (D := D.boundarySeq P W n hn) P.hG (C₁ * α) _ (mul_pos hC₁ hα).le).2 hXreg).2
    rwa [SupportField.supportedConfigValue_toSupported] at h1
  have hWn : ∀ x ∈ Z₁, x ∈ Site.cast (D.boundarySeq P W n hn).size_eq_N0 '' (W : Set (Site S.size)) ∩ (D.boundarySeq P W n hn).toSeqDom.toDomSeq.Ω n := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hW₁W hx, rfl⟩, (D.boundarySeq P W n hn).toSeqDom.mem_toDomSeq_Ω.2 ?_⟩
    change (D.boundarySeq P W n hn).toSeqDom.ef (x.cast (D.boundarySeq P W n hn).size_eq_N0) ∈ _
    rw [(D.boundarySeq P W n hn).ef_eq_emb, Site.cast_symm_cast]
    exact (D.boundarySeq P W n hn).emb_mem_toSeqDom_Ω.2 (hdeep x (hfar x hx))
  have hBP : ∀ μ ν x, PlaqIn Z₁ μ ν x → hs ((plaq V μ ν x : Mat) - 1) ≤ C₁ * α * (a0 T / sp T.L T.k n) ^ 2 := fun μ ν x hx =>
    (hBd n hnk).1 μ ν x ⟨hWn _ hx.1, hWn _ hx.2.1, hWn _ hx.2.2.1, hWn _ hx.2.2.2⟩
  have hsn : 0 < sp T.L T.k n := Lattices.sp_pos T.Lpos n
  have hBJ : ∀ μ x, IsInteriorBond T Z₁ μ x → sp T.L T.k n ^ 3 * ‖current (PairConcrete.aC T) hG V μ x‖ ≤ C₁ * α := fun μ x hx => by
    have h1 := (hBd n hnk).2 μ x (hWn _ hx.1.1) (hWn _ hx.1.2) fun ν hν => by
      obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hx.2 ν hν
      have a5 : x + unit _ ν + unit _ μ ∈ Z₁ := by rw [add_right_comm]; exact a4
      have b5 : x - unit _ ν + unit _ ν + unit _ μ ∈ Z₁ := by rw [add_right_comm]; exact b4
      exact ⟨⟨(hWn _ a1).1, (hWn _ a3).1, (hWn _ a2).1, (hWn _ a5).1⟩, ⟨(hWn _ b1).1, (hWn _ b3).1, (hWn _ b2).1, (hWn _ b5).1⟩⟩
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hsn 3)).1 h1
  have hVG : ∀ μ x, V μ x ∈ G.carrier := by
    change ∀ μ x, (Config.cast D.size_eq_N0 _) μ x ∈ G.carrier
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hΩT : T.Ω (n + 2) = ∅ := by
    show S.toTorus (D.Ω (n + 2)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  -- the form
  obtain ⟨-, -, hAc, -, -, hAb, -⟩ := hAw.moved Z hZ t ht htc hZn
  have hAb' : ∀ x ∈ Z₁, ∀ μ, sp T.L T.k n * ‖𝒜 Z μ x‖ ≤ C₀ * t ∧ (∀ ν, sp T.L T.k n ^ 2 * ‖Dfw (PairConcrete.aC T) V ν (𝒜 Z μ) x‖ ≤ C₀ * t) ∧
      sp T.L T.k n ^ 3 * ‖Ds2 (PairConcrete.aC T) V (D1 (PairConcrete.aC T) V (𝒜 Z)) μ x‖ ≤ C₀ * t := by
    rintro _ ⟨x, hx, rfl⟩ μ
    exact hAb μ x (hfar x hx)
  have HW' := HW T n hSL (Nat.lt_of_succ_le hn) hΩT hmT (e - 1) mw RW (Nat.sub_le e 1) hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1
    (S.toTorus Y) (by rw [hside₁]; exact (D.isCubeUnion_toTorus_iff hg₁).2 hY₁)
    (by
      rw [hYW₁]
      rintro _ ⟨x, hx, rfl⟩
      refine T.mem_toDomSeq_Ω.2 ?_
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact D.emb_mem_toSeqDom_Ω.2 (hWΩ (hW₁W hx))) Set.univ (isWalkSupport_univ _ _ _ _ _)
  simp only [latSupport_univ, Set.inter_univ] at HW'
  exact HW' Z₁
    (by rintro y hy; obtain ⟨x, hx, rfl⟩ := hYf.subset hy.1; exact hY2 x hx x (by rw [dinf_self]; omega)) (by rw [hYW₁]) V (𝒜 Z) (C₁ * α) (C₀ * t) (mul_pos hC₁ hα).le (mul_pos hC₀ ht)
    hVG hAc (fun μ ν x _ hx => hBP μ ν x (by rw [hYW₁] at hx; exact hx)) (fun μ x hx => hBJ μ x (by rw [hYW₁] at hx; exact hx))
    (fun x hx μ => (hAb' x hx μ).1) (fun x hx μ ν => (hAb' x hx μ).2.1 ν) (fun μ x hx => (hAb' x hx.1.1 μ).2.2) n1 n2 n3 n4 c hc hCc hloc X
    (by rw [hYf]; exact hXY) hXi

end MinimiserConstants

end WilsonLoop

end CoreLean

end
