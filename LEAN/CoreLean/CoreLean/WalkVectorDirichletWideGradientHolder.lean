import CoreLean.WalkVectorDirichletWideContraction
import CoreLean.WalkVectorDirichletWideFirstApproximation
import CoreLean.WalkVectorDirichletHolderSum

/-! Output-gradient cutoff Hölder bounds for the retained Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 4600000 in
/-- Both signs of the full output gradient satisfy the cutoff Hölder
estimate on positive-scale blocks, with absolute summability. -/
theorem retained_vector_walk_gradient_holder
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w δ : ℝ, 0 < a_w ∧ 0 < δ ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B₀ Bβ : ℝ, 0 ≤ B₀ ∧ 0 ≤ Bβ ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
          21 * L ≤ S.L ^ (e - m') →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                let D := S.ef ⁻¹' ΩD
                let a := SequenceAverages.a0 S
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let P : Op := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let G₀ := WalkIdentities.G0 H F
                let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
                  (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
                let Rc := LinearMap.toContinuousLinearMap R
                ∀ σ : ℝ, 0 ≤ σ → σ ≤ δ →
                ∀ (b : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (y p : Bp S),
                  1 ≤ S.toDomSeq.sc y.1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  ∀ (i κ : Fin 4) (J : Forms) (m : ℝ), 0 ≤ m →
                  (∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1))) →
                  let Dκ := vectorSignedDiff b (a : ℂ) V κ
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (G₀ ((Rc ^ n) J)) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (cinv P Δ J) i x) ≤
                    (B₀ * Z₀ + Bβ * Zβ) * (a * aB S y) * Real.exp (-(σ * dB S y p)) * m := by
  obtain ⟨mC, eC, mwC, hmC, hmwC, aC, τ, CR, cR, haC, hτ, hCR, hcR, hCon⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mF, eF, mwF, _, _, aF, _, ρ, haF, _, hρ, hFirst⟩ :=
    retained_vector_walk_mixed_first_approximation G hGc hG hconn L hL
  let m₀ := max mC mF
  let e₀ := max eC eF
  let aw := min aC aF
  let δ := min (τ / 2) (ρ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδτ : δ ≤ τ / 2 := min_le_left _ _
  have hδρ : δ ≤ ρ / 2 := min_le_right _ _
  obtain ⟨RM, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hδ hδ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt RM hL'
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * CR * cR) hL'
  let mw := max (max mwC mwF) (max mSum mHalf)
  refine ⟨m₀, e₀, mw, hmC.trans (le_max_left _ _), hmwC.trans ((le_max_left _ _).trans (le_max_left _ _)),
    aw, δ, lt_min haC haF, hδ, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨_, _, A₀, Aβ, _, _, hA₀, hAβ, hLeading⟩ := hFirst βlo βhi hlo hhi
  refine ⟨2 * c * A₀, 2 * c * Aβ, by positivity, by positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hwCF : max mwC mwF ≤ S.mM := (le_max_left _ _).trans hmw
  have hw : max mSum mHalf ≤ S.mM := (le_max_right _ _).trans hmw
  obtain ⟨V, hV, hAgree, hConData⟩ :=
    hCon S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') ((le_max_left _ _).trans he₀)
      ((le_max_left _ _).trans hwCF) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VF, hVF, _, hFData⟩ :=
    hLeading S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm') ((le_max_right _ _).trans he₀)
      ((le_max_right _ _).trans hwCF) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  rw [hVF.trans hV.symm] at hFData
  obtain ⟨hNorm, _, hInv, _, hSumR, hRemainder, _⟩ := hConData
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hMp : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hSize : RM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans hw)).trans
      (le_mul_of_one_le_left hMp.le (by exact_mod_cast S.one_le_R)))
  let bR := CR / (S.L : ℝ) ^ S.mM
  let θ := bR * cR
  have hbR : 0 ≤ bR := div_nonneg hCR hMp.le
  have hθ : 0 ≤ θ := mul_nonneg hbR hcR
  have hHalf : θ ≤ 1 / 2 := by
    have he := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hw))
    calc
      _ = (CR * cR) / (S.L : ℝ) ^ S.mM := by dsimp only [θ, bR]; ring
      _ ≤ _ := (div_le_iff₀ hMp).2 (by linarith only [he])
  have hSSum := (hSum S hSL hSize).2 (ρ / 2) hδρ
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro σ hσ hσδ b β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ i κ J m hm hJ
  have hστ := hσδ.trans hδτ
  have hσρ := hσδ.trans hδρ
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG V
  let G₀ := WalkIdentities.G0 H F
  let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
    (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
  let Rc := LinearMap.toContinuousLinearMap R
  let Q := vectorSignedDiff b (a : ℂ) V κ * G₀
  let B := (A₀ * Z₀ + Aβ * Zβ) * (a * aB S y)
  let K := B * c * Real.exp (-(σ * dB S y p)) * m
  have hB : 0 ≤ B := mul_nonneg
    (add_nonneg (mul_nonneg hA₀ hZ₀) (mul_nonneg hAβ hZβ))
    (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJPow (n : ℕ) (j : Fin 4) (z : Site (SequenceAverages.N0 S)) :
      ‖(Rc ^ n) J j z‖ ≤ (θ ^ n * m) * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) := by
    induction n generalizing j z with
    | zero => simpa only [pow_zero, one_apply_eq_self, one_mul] using hJ j z
    | succ n ih =>
      have h := vector_operator_weighted_profile S R hbR hτ.le hσ hστ hSumR hRemainder p
        ((Rc ^ n) J) (mul_nonneg (pow_nonneg hθ _) hm) ih j z
      rw [pow_succ', mul_apply_eq_comp]
      exact h.trans_eq (by dsimp only [θ]; ring)
  let Qi : Forms →ₗ[ℂ] (Site (SequenceAverages.N0 S) → Mat) := (LinearMap.proj i).comp Q
  have hTerm (n : ℕ) : holderNorm S.L (S.toDomSeq.sc y.1) V β
      (fun (_ : Unit) x => (ζ x : ℂ) • Qi ((Rc ^ n) J) x) ≤ K * θ ^ n := by
    have h := vector_weighted_holder_of_block_rows V Q y p i ζ hσ hσρ hB (hSSum y)
      (fun z f k hk hf hs => (hFData b false β hβlo hβhi y z hy ζ Z₀ Zβ hZ₀ hZβ hζ).1 i κ f k hk hf hs)
      ((Rc ^ n) J) (mul_nonneg (pow_nonneg hθ _) hm) (hJPow n)
    exact h.trans_eq (by dsimp only [K]; ring)
  have h := vector_cutoff_holder_of_geometric_series V (S.toDomSeq.sc y.1) β ζ Qi Rc J
    hNorm hK hθ hHalf hTerm
  refine ⟨h.1, ?_⟩
  change holderNorm S.L (S.toDomSeq.sc y.1) V β
    (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff b (a : ℂ) V κ (cinv P Δ J) i x) ≤ _
  rw [hInv]
  exact h.2.trans_eq (by dsimp only [K, B]; ring)

end WalkLocal
end CoreLean

