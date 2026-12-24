module

public import CoreLean.WalkVectorDirichletWideValueGradient
public import CoreLean.WalkVectorDirichletWideMixedBackground

@[expose] public section

/-! Cutoff Hölder estimates for undifferentiated vector Green values. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 4500000 in
-- The local modulus follows by telescoping the signed gradient along a shortest path.
/-- The undifferentiated vector Green value has a quadratic cutoff
Hölder estimate in the real background, at the block and final
scales. This includes exponent zero and both series are absolutely
summable in the stated seminorms. -/
theorem retained_vector_walk_value_holder_background
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ C : ℝ, 0 < a_w ∧ 0 < σ ∧ 0 ≤ C ∧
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
                ∀ (p : Bp S) (J : Forms) (m : ℝ), 0 ≤ m →
                  (∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
                  ∀ (i : Fin 4) (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ 1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  let B := C * (Z₀ + Zβ) * ((a * aB S y) ^ 2 * Real.exp (-(σ * dB S y p)) * m)
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • G₀ ((Rc ^ n) J) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • cinv P Δ J i x) ≤ B ∧
                  Summable (fun n : ℕ => holderNorm S.L S.k U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • G₀ ((Rc ^ n) J) i x)) ∧
                  holderNorm S.L S.k U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • cinv P Δ J i x) ≤
                    (((S.L : ℝ) ^ S.k) / aB S y) ^ β * B := by
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, σ, Bv, Bg, haV, hσ, hBv, hBg, hValue⟩ :=
    retained_vector_walk_value_and_gradient G hGc hG hconn L hL
  obtain ⟨R₀, _, _, _, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let mw := max mwV mSum
  let aw := min aV (1 / (32 * (L : ℝ)))
  have hLp : (0 : ℝ) < L := zero_lt_one.trans hL'
  have haw : 0 < aw := lt_min haV (by positivity)
  let ε₀ := σ / 2 ^ 20
  let D₀ := 2 * Bg * (L : ℝ) * Real.exp (ε₀ * (8 * L) + σ * (8 * L + 2))
  let M₀ := Bv * (L : ℝ) ^ 2 * Real.exp (2 * (ε₀ * (8 * L)) + σ * (8 * L + 2))
  let C := D₀ + 3 * M₀
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨mV, eV, mw, hmV, hmwV.trans (le_max_left _ _), aw, σ, C, haw, hσ,
    by dsimp only [C]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
  have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow), hLr]
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRM₃, hLr]
  have hSmallA : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
    rw [hSL]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans
      (hSmall.trans (min_le_right _ _))
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * (S.L : ℝ))).1 hSmallA
  have hαF : 12 * (S.L : ℝ) * α₁ ≤ 1 := by
    linarith only [hα, mul_nonneg hLr.le hα₁]
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hPow : R₀ ≤ (S.L : ℝ) ^ S.mM := by
      rw [hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans hmw))
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hPow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.one_le_R))
  obtain ⟨⟨hε, hεUpper⟩, _⟩ := hSum S hSL hSize
  obtain ⟨V, hV, hAgree, _, hGreen⟩ :=
    hValue S hSL hM hR hme heM hTor he hm' he₀ ((le_max_left _ _).trans hmw) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  have hGreen := hGreen σ hσ.le le_rfl
  have hPaths := (retained_walk_transports_truncD G hM hR hme heM hD hW hRM₃
    (by simpa only [hSL] using hRe) U₀ hU₀ A hα₁ hα hA).1
  rw [← hV] at hPaths
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro p J m hm hJ i y β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ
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
  let u := cinv P Δ J
  let f (x : Site (SequenceAverages.N0 S)) := (ζ x : ℂ) • u i x
  let v (n : ℕ) (x : Site (SequenceAverages.N0 S)) := G₀ ((Rc ^ n) J) i x
  let W := (a * aB S y) ^ 2 * Real.exp (-(σ * dB S y p)) * m
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  let M := M₀ * W
  let B := D₀ * W
  have hM₀' : 0 ≤ M := mul_nonneg hM₀ hW₀
  have hB₀' : 0 ≤ B := mul_nonneg hD₀ hW₀
  have hM (j x) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) : ‖u j x‖ ≤ M := by
    have hx' : (Blocks.dinf x y.1 : ℝ) < aB S y := by dsimp only [aB]; exact_mod_cast hx
    have hY : S.dF y.1 x ≤ 8 * S.L := dF_cube_le S hRM₂ (by
      change (Blocks.dinf x y.1 : ℝ) < 2 * aB S y
      linarith only [hx', aB_pos S y])
    have hY' := (S.dF_triangle y.1 x (bc S.toDomSeq x)).trans (add_le_add hY (dF_bc_le S x))
    have hD' : dB S y p ≤ S.dF (bc S.toDomSeq x) p.1 + (8 * S.L + 2) := by
      change S.dF y.1 p.1 ≤ _
      linarith only [S.dF_triangle y.1 (bc S.toDomSeq x) p.1, hY']
    have hE : Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) ≤
        Real.exp (σ * (8 * S.L + 2)) * Real.exp (-(σ * dB S y p)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hD' hσ.le])
    have hSpacing : vectorBlockSpacing S x ≤
        (S.L : ℝ) * (a * aB S y) * Real.exp (ε₀ * (8 * S.L)) := by
      have ht := (pow_sc_le_dF S y.1 x).1
      have he : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 x ≤
          ε₀ * (8 * S.L) :=
        mul_le_mul hεUpper hY (S.dF_nonneg _ _) (by dsimp only [ε₀]; positivity)
      have hf := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1)
      exact (mul_le_mul_of_nonneg_left (ht.trans hf) (SequenceAverages.a0_pos S).le).trans_eq
        (by dsimp only [a, aB]; ring)
    refine (hGreen p J m hm hJ j x).2.1.trans ?_
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hSpacing 2) hBv
    have he := mul_le_mul_of_nonneg_right (mul_le_mul hp hE (Real.exp_pos _).le (by positivity)) hm
    have hExp : Real.exp (ε₀ * (8 * S.L)) ^ 2 * Real.exp (σ * (8 * S.L + 2)) =
        Real.exp (2 * ε₀ * (8 * S.L) + σ * (8 * S.L + 2)) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine he.trans_eq ?_
    calc
      _ = Bv * (S.L : ℝ) ^ 2 *
          (Real.exp (ε₀ * (8 * S.L)) ^ 2 * Real.exp (σ * (8 * S.L + 2))) * W := by
        dsimp only [W]
        ring
      _ = M := by rw [hExp]; dsimp only [M, M₀]; rw [hSL]; ring
  have hGrad (d i κ x) : ‖vectorSignedDiff d (a : ℂ) V κ u i x‖ ≤
      (Bg * m) * SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    exact ((hGreen p J m hm hJ i x).2.2 d κ).2.trans_eq (by dsimp only [vectorBlockSpacing]; ring)
  have hMod (j : Fin 4) (x x' : Site (SequenceAverages.N0 S))
      (γ : List (Bond (SequenceAverages.N0 S)))
      (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
      (hγ : IsShortest x x' γ) :
      ‖Ad (V.hol γ) (u j x') - u j x‖ ≤
        ((Blocks.d1 x x' : ℝ) / aB S y) ^ β * B := by
    have he := vector_block_holder_of_weighted_gradient hRM₂ V y p
      (β := 1) (by norm_num) le_rfl hσ.le (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg hBg hm) (hPaths y) u hGrad j x x' γ hx hne hd hγ
    dsimp only at he
    let t := (Blocks.d1 x x' : ℝ) / aB S y
    have ht : 0 < t := div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).2 (by dsimp only [aB]; exact_mod_cast hd)
    have htβ := Real.rpow_le_rpow_of_exponent_ge ht ht₁ hβ₁
    have hE : Real.exp ((Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * (8 * S.L) +
          σ * (8 * S.L + 2)) ≤ Real.exp (ε₀ * (8 * S.L) + σ * (8 * S.L + 2)) :=
      Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hεUpper (by positivity)) le_rfl)
    refine he.trans ?_
    dsimp only [B, D₀, W]
    rw [← hSL]
    have hC : 0 ≤ 2 * (Bg * m) * (S.L : ℝ) := by positivity
    calc
      _ ≤ t ^ β * (2 * (Bg * m) * S.L * Real.exp (ε₀ * (8 * S.L) + σ * (8 * S.L + 2)) *
          (SequenceAverages.a0 S * aB S y) ^ 2 * Real.exp (-(σ * S.dF y.1 p.1))) := by
        exact mul_le_mul htβ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC) (sq_nonneg _))
          (Real.exp_pos _).le) (by positivity) (Real.rpow_nonneg ht.le _)
      _ = _ := by dsimp only [a, dB]; ring
  have hLocalV := vector_cutoff_holder_le_of_local V y u ζ
    (by norm_num : (1 : ℝ) ≤ 2) hM₀' hB₀' hZ₀ hZβ (hPaths y) hζ.supported hζ.norm_le hζ.modulus hM hMod
  have hLocalVi : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) ≤ Z₀ * B + 2 * Zβ * M := by
    refine (holderNorm_le_iff (by positivity)).2 ?_
    intro _ x x' γ hne hd hγ
    exact (le_holderNorm (f := fun i x => (ζ x : ℂ) • u i x) (U := V) (β := β)
      i hne hd hγ).trans hLocalV
  have hF (x) : ‖f x‖ ≤ Z₀ * M := by
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · dsimp only [f]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le x) (hM i x hx) (norm_nonneg _) hZ₀
    · simp only [f, hζ.supported x (le_of_not_gt hx), Complex.ofReal_zero, zero_smul, norm_zero]
      positivity
  have hComp := (retained_walk_holder_compare_truncD S G hW hRM₃ U₀ hU₀ A hα₁ hα hA
    y hβ₁ (mul_nonneg hZ₀ hM₀') f hF (fun x hx => by
      simp only [f, hζ.supported x hx, Complex.ofReal_zero, zero_smul])).2
  rw [← hV] at hComp
  have hUnit (μ x) : (U₀ μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU₀ μ x)
  have hPath : VectorBlockTransports S U₀ y 2 := by
    intro z γ _ _ _ Z
    rw [SupportCont.opNorm_Ad_unitary (hol_unitary U₀ hUnit γ)]
    linarith only [norm_nonneg Z]
  have hPoint (x) : Summable (fun n => ‖v n x‖) := (hGreen p J m hm hJ i x).1
  have hs := block_cutoff_summable_of_pointwise S U₀ y hβ₁ hZ₀ hPath ζ hζ v hPoint
  have hReal := hComp.trans (add_le_add hLocalVi (mul_le_of_le_one_left (mul_nonneg hZ₀ hM₀') hαF))
  have hBnd : holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => f x) + 2 * (Z₀ * M) ≤
      C * (Z₀ + Zβ) * W := by
    refine (add_le_add hReal le_rfl).trans ?_
    dsimp only [C, B, M]
    nlinarith only [mul_nonneg hZβ (mul_nonneg hD₀ hW₀),
      mul_nonneg hZβ (mul_nonneg hM₀ hW₀)]
  refine ⟨hs, (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (Z₀ * M))).trans hBnd, ?_, ?_⟩
  · classical
    let Fv (n : ℕ) := Z₀ * ∑ z : Site (SequenceAverages.N0 S), ‖v n z‖
    let Q := (((S.L : ℝ) ^ S.k) / aB S y) ^ β
    have hFv : Summable Fv := (summable_sum fun x _ => hPoint x).mul_left Z₀
    refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_ ((hs.add (hFv.mul_left 2)).mul_left Q)
    intro n
    have hFv₀ : 0 ≤ Fv n := by dsimp only [Fv]; positivity
    have hvF (x) : ‖(ζ x : ℂ) • v n x‖ ≤ Fv n := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le x) (Finset.single_le_sum (fun z _ => norm_nonneg (v n z))
        (Finset.mem_univ x)) (norm_nonneg _) hZ₀
    exact holderNorm_unitary_scale_upper U₀ hUnit S.Lpos hβ₀ hFv₀
      (fun x => (ζ x : ℂ) • v n x) hvF
  · exact (holderNorm_unitary_scale_upper (j := S.toDomSeq.sc y.1) (k := S.k)
      U₀ hUnit S.Lpos hβ₀ (mul_nonneg hZ₀ hM₀') f hF).trans
        (mul_le_mul_of_nonneg_left hBnd (by positivity))

end WalkLocal
end CoreLean
