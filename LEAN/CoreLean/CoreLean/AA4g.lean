module

public import CoreLean.AA4f2

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4g: the size of the quadruple in `𝔔^γ_v(□)`

The step "The second entry" (core l. 20631) for `r = 0`: with `□̃⁹ ⊂ Y^♯`, the size `vxSize` of
`(e^{ia₀A'}U, K, ψ, p'')` is at most `6L³γ₀`. The suprema of `K` and `ψ` contribute `L²γ₀` each, their Hölder numbers with
the transports of `𝐔` contribute `2L³γ₀ + 12L^jε · L²γ₀ ≤ 2L³γ₀ + L²γ₀/4` each (`holdIn_move_le`, `ε = L²n'/L^j`), and
`p''` contributes `L³γ₀ + L²γ₀` (`p''_aj`); `L ≥ 4`.
* `vx_of_argument`. -/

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
/-- **The size of the quadruple in `𝔔^γ_v(□)`** (see the module documentation). -/
theorem vx_of_argument (G : GaugeGroup N) {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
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
    (hn'L : (S.L : ℝ) ^ 2 * n' ≤ 1 / 48)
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
    vxSize q β (⟨Ub, K, ψ, p''⟩ : Quad (walkSeq S n mw hmw hC) N) ≤ 6 * (S.L : ℝ) ^ 3 * γ₀ := by
  intro Ub aC p''
  obtain ⟨hF, hbox⟩ := enl9_facts hD hnk hT10 hsz hY hq hsub
  have hQ' : ∀ x ∈ enl q 9, x ∈ fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) ∧
      sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x := fun x hx => ⟨(hF x hx).1, (hF x hx).2.2⟩
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL4' : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hsp0 := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
  have hβ1 : β ≤ 1 := hββ.trans hβd1
  -- the bound of the move on `□̃⁹`
  set ε := (S.L : ℝ) ^ 2 * n' / (S.L : ℝ) ^ (q.1 : ℕ) with hεdef
  have hLj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
  have hLjε : (S.L : ℝ) ^ (q.1 : ℕ) * ε = (S.L : ℝ) ^ 2 * n' := by rw [hεdef]; field_simp
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hε : ε ≤ 1 / 32 := by
    have : ε ≤ (S.L : ℝ) ^ 2 * n' := div_le_self (by positivity) hLj1
    linarith
  have hLε : 6 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) ≤ 1 / 2 := by rw [hLjε]; linarith
  have hY9 : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl q 9 → t.plus ∈ enl q 9 →
      ‖Yb U (PairConcrete.aC S • A') t‖ ≤ ε :=
    norm_Yb_le G hU _ fun μ y hy _ => move_bound_near U A' hn'0 hn' μ (hsub hy) (hF y hy).2.2
  have hUv : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ enl q 9 → t.plus ∈ enl q 9 → U.val t ∈ G.carrier := by
    intro t _ _
    unfold Config.val
    split_ifs
    · exact hU _ _
    · exact G.carrier.inv_mem (hU _ _)
  have hg0 : 0 ≤ (S.L : ℝ) ^ 2 * γ₀ := by positivity
  have hh0 : 0 ≤ 2 * (S.L : ℝ) ^ 3 * γ₀ := by positivity
  -- `K`
  have hK1 : sp S.L S.k q.1 ^ 2 * supIn (S := walkSeq S n mw hmw hC) (fun i : Fin 4 × Fin 4 => K i.1 i.2) (plaqIn (enl q 9)) ≤
      (S.L : ℝ) ^ 2 * γ₀ :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) hg0 fun i x hx => localSize_K_sup h hKa hγ₀ hQ' i x hx
  have hK2 : sp S.L S.k q.1 ^ 2 * holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ub β (fun i : Fin 4 × Fin 4 => K i.1 i.2)
      (plaqIn (enl q 9)) (enl q 9) ≤ 2 * (S.L : ℝ) ^ 3 * γ₀ +
        12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * γ₀) :=
    holdIn_move_le (S := walkSeq S n mw hmw hC) G (q.1 : ℕ) U (PairConcrete.aC S • A') hβ0 hβ1
      (fun i : Fin 4 × Fin 4 => K i.1 i.2) (plaqIn (enl q 9)) (enl q 9) hg0 hh0 hε0 hε hLε hUv hY9
      (fun i x hx => localSize_K_sup h hKa hγ₀ hQ' i x hx)
      (fun i x x' γ hx hx' hne hd hγ _ =>
        localSize_K_hol G hU h hKa hγ₀ hβ0 hββ hβd1 hF hbox i x x' γ hx hx' hne hd hγ)
  -- `ψ`
  have hψ1 : sp S.L S.k q.1 ^ 2 * supIn (S := walkSeq S n mw hmw hC) (fun _ : Unit => ψ) (siteIn (enl q 9)) ≤
      (S.L : ℝ) ^ 2 * γ₀ :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) hg0 fun _ x hx => localSize_ψ_sup h hQ' x hx
  have hψ2 : sp S.L S.k q.1 ^ 2 * holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ub β (fun _ : Unit => ψ) (siteIn (enl q 9)) (enl q 9) ≤
      2 * (S.L : ℝ) ^ 3 * γ₀ + 12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * γ₀) :=
    holdIn_move_le (S := walkSeq S n mw hmw hC) G (q.1 : ℕ) U (PairConcrete.aC S • A') hβ0 hβ1
      (fun _ : Unit => ψ) (siteIn (enl q 9)) (enl q 9) hg0 hh0 hε0 hε hLε hUv hY9
      (fun _ x hx => localSize_ψ_sup h hQ' x hx)
      (fun _ x x' γ hx hx' hne hd hγ _ =>
        localSize_ψ_hol G hU h hγ₀ hβ0 hββ hβd1 hF hbox x x' γ hx hx' hne hd hγ)
  -- `p''`
  have hp1 : sp S.L S.k q.1 ^ 3 * supIn (S := walkSeq S n mw hmw hC) p'' (bondIn (enl q 9)) ≤
      (S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀ :=
    supIn_scaled_le (S := walkSeq S n mw hmw hC) _ _ (by positivity) (by positivity) fun μ x hx => by
      by_cases hI : IsInteriorBond S (fineSet S Ysh) μ x
      · have e : p'' μ x = p μ x + (Ds2 (PairConcrete.aC S) U K μ x -
            Ds2 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) K μ x) +
            (D0 (PairConcrete.aC S) U ψ μ x - D0 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) ψ μ x) := by
          simp only [p'', if_pos hI]; rfl
        rw [e]
        exact p''_aj G hD hsz hq hsub U hU A' hn'0 hn' hn'L h hγ₀ μ x hx.1 hx.2 hI
      · have e : p'' μ x = 0 := by simp only [p'', if_neg hI]
        rw [e, norm_zero, mul_zero]; positivity
  -- the sum
  have h12 : 12 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * γ₀) ≤ (S.L : ℝ) ^ 2 * γ₀ / 4 := by
    rw [hLjε]
    have : 12 * ((S.L : ℝ) ^ 2 * n') ≤ 1 / 4 := by linarith
    nlinarith
  have hL23 : (S.L : ℝ) ^ 2 * γ₀ ≤ (S.L : ℝ) ^ 3 * γ₀ / 4 := by
    have : (S.L : ℝ) ^ 3 = S.L * (S.L : ℝ) ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ (S.L : ℝ) ^ 2 * γ₀ := by positivity
    nlinarith
  show sp S.L S.k q.1 ^ 2 * (supIn (S := walkSeq S n mw hmw hC) (fun i : Fin 4 × Fin 4 => K i.1 i.2) (plaqIn (enl q 9)) +
      holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ub β (fun i : Fin 4 × Fin 4 => K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 2 * (supIn (S := walkSeq S n mw hmw hC) (fun _ : Unit => ψ) (siteIn (enl q 9)) +
      holdIn (S := walkSeq S n mw hmw hC) (q.1 : ℕ) Ub β (fun _ : Unit => ψ) (siteIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 3 * supIn (S := walkSeq S n mw hmw hC) p'' (bondIn (enl q 9)) ≤ _
  rw [mul_add, mul_add]
  linarith

end WalkFamilies
end CoreLean

end
