module

public import CoreLean.AA5a

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA5b: the size of `q_z` in `𝔔^γ_v(□)`

The step "The quadruples `q_z`" (core l. 20633): the size of `q_z = Quad.mix U A' K ψ p'' z` is at most
`6L³(1 + |z|)γ₀`. The mixed data satisfy the hypotheses of AA4g with `(1 + |z|)γ₀` and `(1 + |z|)n'` (AA5a), and the form
`p_R'' + izp_I''` is at most `(1 + |z|)` times `p''` (`p''_aj`).
* `vx_of_argument_mix`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The size of `q_z` in `𝔔^γ_v(□)`** (see the module documentation). -/
theorem vx_of_argument_mix (G : GaugeGroup N) {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S Ysh)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier) (A' : Form1 N (SequenceAverages.N0 S))
    {n' : ℝ} (hn'0 : 0 ≤ n')
    (hn' : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n')
    (z : ℂ) (hn'L : (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') ≤ 1 / 48)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (hKa : ∀ μ ν x, K ν μ x = -K μ ν x)
    {β βd γ₀ : ℝ} (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1)
    (h : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) U βd γ₀ K ψ p) (hγ₀ : 0 ≤ γ₀) (hL4 : 4 ≤ S.L) :
    let Ub := moveC U (PairConcrete.aC S • A')
    let aC := PairConcrete.aC S
    let p'' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
      if IsInteriorBond S (fineSet S Ysh) μ x then
        p μ x + (Ds2 aC U K μ x - Ds2 aC Ub K μ x) + (D0 aC U ψ μ x - D0 aC Ub ψ μ x)
      else 0
    vxSize q β (Quad.mix (S := walkSeq S n mw hmw hC) U A' K ψ p'' z) ≤ 6 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) := by
  intro Ub aC p''
  have hz1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz0 : (0 : ℝ) ≤ 1 + ‖z‖ := by linarith
  have hn'L0 : (S.L : ℝ) ^ 2 * n' ≤ 1 / 48 := by
    refine le_trans ?_ hn'L
    have : n' ≤ (1 + ‖z‖) * n' := le_mul_of_one_le_left hn'0 hz1
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- the mixed data
  set A'' : Form1 N (SequenceAverages.N0 S) := fun μ y => mixMat z (A' μ y) with hA''
  set Kz : Form2 N (SequenceAverages.N0 S) := fun μ ν y => mixMat z (K μ ν y) with hKz
  set ψz : Form0 N (SequenceAverages.N0 S) := fun y => mixMat z (ψ y) with hψz
  set pz : Form1 N (SequenceAverages.N0 S) := fun μ y => mixMat z (p μ y) with hpz
  have hKaz : ∀ μ ν x, Kz ν μ x = -Kz μ ν x := fun μ ν x => by
    simp only [hKz, hKa μ ν x, mixMat_neg]
  have hz : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) U βd ((1 + ‖z‖) * γ₀) Kz ψz pz :=
    localSize_mix G hU hγ₀ h z
  have hγz : 0 ≤ (1 + ‖z‖) * γ₀ := by positivity
  have hn''0 : 0 ≤ (1 + ‖z‖) * n' := by positivity
  have hn'' : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A'' μ x‖ + vectorBlockSpacing S x ^ 2 *
      ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A'' q x‖ ≤ (1 + ‖z‖) * n' :=
    fun x hx => formBound_mix G hU A' z x (hn' x hx)
  obtain ⟨hF, hbox⟩ := enl9_facts hD hnk hT10 hsz hY hq hsub
  have hQ' : ∀ x ∈ enl q 9, x ∈ fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) ∧
      sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x := fun x hx => ⟨(hF x hx).1, (hF x hx).2.2⟩
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL4' : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hsp0 := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
  have hβ1 : β ≤ 1 := hββ.trans hβd1
  -- the bound of the move on `□̃⁹`
  set ε := (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') / (S.L : ℝ) ^ (q.1 : ℕ) with hεdef
  have hLj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
  have hLjε : (S.L : ℝ) ^ (q.1 : ℕ) * ε = (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') := by rw [hεdef]; field_simp
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hε : ε ≤ 1 / 32 := by
    have : ε ≤ (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n') := div_le_self (by positivity) hLj1
    linarith
  have hLε : 6 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) ≤ 1 / 2 := by rw [hLjε]; linarith
  have hY9 : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl q 9 → t.plus ∈ enl q 9 →
      ‖Yb U (PairConcrete.aC S • A'') t‖ ≤ ε :=
    norm_Yb_le G hU _ fun μ y hy _ => move_bound_near U A'' hn''0 hn'' μ (hsub hy) (hF y hy).2.2
  have hUv : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl q 9 → t.plus ∈ enl q 9 → U.val t ∈ G.carrier := by
    intro t _ _
    unfold Config.val
    split_ifs
    · exact hU _ _
    · exact G.carrier.inv_mem (hU _ _)
  have hg0 : 0 ≤ (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) := by positivity
  have hh0 : 0 ≤ 2 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) := by positivity
  set Ubz := moveC U (PairConcrete.aC S • A'') with hUbz
  -- `K`
  have hK1 : sp S.L S.k q.1 ^ 2 * supIn (S := walkSeq S n mw hmw hC) (fun i : Fin 4 × Fin 4 => Kz i.1 i.2) (plaqIn (enl q 9)) ≤
      (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) hg0 fun i x hx =>
      localSize_K_sup hz hKaz hγz hQ' i x hx
  have hK2 : sp S.L S.k q.1 ^ 2 * holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ubz β (fun i : Fin 4 × Fin 4 => Kz i.1 i.2)
      (plaqIn (enl q 9)) (enl q 9) ≤ 2 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) +
        12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀)) :=
    holdIn_move_le (S := walkSeq S n mw hmw hC) G (q.1 : ℕ) U (PairConcrete.aC S • A'') hβ0 hβ1
      (fun i : Fin 4 × Fin 4 => Kz i.1 i.2) (plaqIn (enl q 9)) (enl q 9) hg0 hh0 hε0 hε hLε hUv hY9
      (fun i x hx => localSize_K_sup hz hKaz hγz hQ' i x hx)
      (fun i x x' γ hx hx' hne hd hγ _ =>
        localSize_K_hol G hU hz hKaz hγz hβ0 hββ hβd1 hF hbox i x x' γ hx hx' hne hd hγ)
  -- `ψ`
  have hψ1 : sp S.L S.k q.1 ^ 2 * supIn (S := walkSeq S n mw hmw hC) (fun _ : Unit => ψz) (siteIn (enl q 9)) ≤
      (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) hg0 fun _ x hx => localSize_ψ_sup hz hQ' x hx
  have hψ2 : sp S.L S.k q.1 ^ 2 * holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ubz β (fun _ : Unit => ψz) (siteIn (enl q 9)) (enl q 9) ≤
      2 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) +
        12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀)) :=
    holdIn_move_le (S := walkSeq S n mw hmw hC) G (q.1 : ℕ) U (PairConcrete.aC S • A'') hβ0 hβ1
      (fun _ : Unit => ψz) (siteIn (enl q 9)) (enl q 9) hg0 hh0 hε0 hε hLε hUv hY9
      (fun _ x hx => localSize_ψ_sup hz hQ' x hx)
      (fun _ x x' γ hx hx' hne hd hγ _ =>
        localSize_ψ_hol G hU hz hγz hβ0 hββ hβd1 hF hbox x x' γ hx hx' hne hd hγ)
  -- `p''`
  have hp0 : ∀ μ x, bondIn (enl q 9) μ x → sp S.L S.k q.1 ^ 3 * ‖p'' μ x‖ ≤
      (S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀ := fun μ x hx => by
      by_cases hI : IsInteriorBond S (fineSet S Ysh) μ x
      · have e : p'' μ x = p μ x + (Ds2 (PairConcrete.aC S) U K μ x -
            Ds2 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) K μ x) +
            (D0 (PairConcrete.aC S) U ψ μ x - D0 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) ψ μ x) := by
          simp only [p'', if_pos hI]; rfl
        rw [e]
        exact p''_aj G hD hsz hq hsub U hU A' hn'0 hn' hn'L0 h hγ₀ μ x hx.1 hx.2 hI
      · have e : p'' μ x = 0 := by simp only [p'', if_neg hI]
        rw [e, norm_zero, mul_zero]; positivity
  have hp1 : sp S.L S.k q.1 ^ 3 * supIn (S := walkSeq S n mw hmw hC) (fun μ x => mixMat z (p'' μ x))
      (bondIn (enl q 9)) ≤ (1 + ‖z‖) * ((S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀) :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) (by positivity) fun μ x hx =>
      calc sp S.L S.k q.1 ^ 3 * ‖mixMat z (p'' μ x)‖ ≤ sp S.L S.k q.1 ^ 3 * ((1 + ‖z‖) * ‖p'' μ x‖) :=
            mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
        _ = (1 + ‖z‖) * (sp S.L S.k q.1 ^ 3 * ‖p'' μ x‖) := by ring
        _ ≤ (1 + ‖z‖) * ((S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀) := mul_le_mul_of_nonneg_left (hp0 μ x hx) hz0
  -- the sum
  have h12 : 12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀)) ≤
      (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) / 4 := by
    rw [hLjε]
    have : 12 * ((S.L : ℝ) ^ 2 * ((1 + ‖z‖) * n')) ≤ 1 / 4 := by linarith
    nlinarith
  have hL23 : (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) ≤ (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) / 4 := by
    have : (S.L : ℝ) ^ 3 = S.L * (S.L : ℝ) ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) := by positivity
    nlinarith
  show sp S.L S.k q.1 ^ 2 * (supIn (S := walkSeq S n mw hmw hC) (fun i : Fin 4 × Fin 4 => Kz i.1 i.2) (plaqIn (enl q 9)) +
      holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ubz β (fun i : Fin 4 × Fin 4 => Kz i.1 i.2) (plaqIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 2 * (supIn (S := walkSeq S n mw hmw hC) (fun _ : Unit => ψz) (siteIn (enl q 9)) +
      holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ubz β (fun _ : Unit => ψz) (siteIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 3 * supIn (S := walkSeq S n mw hmw hC) (fun μ x => mixMat z (p'' μ x))
      (bondIn (enl q 9)) ≤ _
  rw [mul_add, mul_add]
  have e1 : (1 + ‖z‖) * ((S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀) =
      (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀) + (S.L : ℝ) ^ 2 * ((1 + ‖z‖) * γ₀) := by ring
  linarith

end WalkFamilies
end CoreLean

end
