module

public import CoreLean.AA4f

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4f2: the bound of `p''` on `□̃⁹`

See AA4f.
* `plaqIn_mono'`, `isInteriorBond_mono`, `p''_aj`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem plaqIn_mono' {n : ℕ} {W W' : Set (Site n)} (h : W ⊆ W') {μ ν : Fin 4} {x : Site n}
    (hP : LatticePaths.PlaqIn W μ ν x) : LatticePaths.PlaqIn W' μ ν x :=
  ⟨h hP.1, h hP.2.1, h hP.2.2.1, h hP.2.2.2⟩

theorem isInteriorBond_mono {S : SeqDom} {W W' : Set (Site (SequenceAverages.N0 S))} (h : W ⊆ W') {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S W μ x) : IsInteriorBond S W' μ x :=
  ⟨⟨h hI.1.1, h hI.1.2⟩, fun ν hν => ⟨plaqIn_mono' h (hI.2 ν hν).1, plaqIn_mono' h (hI.2 ν hν).2⟩⟩

/-- **The bound of `p''` on `□̃⁹`** (see AA4f). -/
theorem p''_aj (G : GaugeGroup N) {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) {Ysh : Set (Tor (ellT S.L S.mT))}
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S Ysh)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier) (A' : Form1 N (SequenceAverages.N0 S))
    {n' : ℝ} (hn'0 : 0 ≤ n')
    (hn' : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n')
    (hn'L : (S.L : ℝ) ^ 2 * n' ≤ 1 / 48)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    {βd γ₀ : ℝ} (h : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) U βd γ₀ K ψ p) (hγ₀ : 0 ≤ γ₀)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ enl q 9) (hx1 : x + unit _ μ ∈ enl q 9)
    (hI : IsInteriorBond S (fineSet S Ysh) μ x) :
    sp S.L S.k q.1 ^ 3 * ‖p μ x + (Ds2 (PairConcrete.aC S) U K μ x -
        Ds2 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) K μ x) +
      (D0 (PairConcrete.aC S) U ψ μ x - D0 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) ψ μ x)‖ ≤
      (S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀ := by
  set Yt := tilde S (gridSide S (S.L ^ S.mM) n) Ysh
  have hYt : fineSet S Ysh ⊆ fineSet S Yt := fun y hy => Or.inl hy
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hsp0 := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
  have hsp : sp S.L S.k q.1 = (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S := by
    simp only [Lattices.sp, SequenceAverages.a0]
  set ε := (S.L : ℝ) ^ 2 * n' / (S.L : ℝ) ^ (q.1 : ℕ) with hεdef
  have hLj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
  have hLjε : (S.L : ℝ) ^ (q.1 : ℕ) * ε = (S.L : ℝ) ^ 2 * n' := by
    rw [hεdef]; field_simp
  have hε : ε ≤ 1 / 32 := by
    have : ε ≤ (S.L : ℝ) ^ 2 * n' := div_le_self (by positivity) hLj1
    linarith
  -- the sites with `a_j ≤ La`
  let X : Set (Site (SequenceAverages.N0 S)) :=
    {y | y ∈ fineSet S Ysh ∧ sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S y}
  have hB : ∀ ν y, y ∈ X → y + unit _ ν ∈ X → ‖(PairConcrete.aC S • A') ν y‖ ≤ ε :=
    fun ν y hy _ => move_bound_near U A' hn'0 hn' ν hy.1 hy.2
  have hxX : x ∈ X := ⟨hsub hx, aj_le_L_unit hD hsz hq (r := 0) (Nat.zero_le _) hx⟩
  have hx1X : x + unit _ μ ∈ X := ⟨hsub hx1, aj_le_L_unit hD hsz hq (r := 0) (Nat.zero_le _) hx1⟩
  have hyX : ∀ ν, ν ≠ μ → x - unit _ ν ∈ X := fun ν hν => by
    refine ⟨(hI.2 ν hν).2.1, aj_le_L_unit_near hD hsz hq ?_⟩
    have h1 : dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) ≤
        (((9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hx
    have h2 : dist (S.ef (x - unit _ ν)) (S.ef x) ≤ SequenceAverages.a0 S := by
      rw [dist_comm]; exact dist_ef_sub_unit x ν
    have h3 : SequenceAverages.a0 S ≤ sM (walkSeq S n mw hmw hC) q.1 := by
      change SequenceAverages.a0 S ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k q.1
      rw [hsp]
      have : (1 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
      nlinarith
    have hRW : (0 : ℝ) ≤ RW := by positivity
    calc dist ((walkSeq S n mw hmw hC).ef (x - unit _ ν)) (cubeC hM hR (q := q))
        ≤ dist (S.ef (x - unit _ ν)) (S.ef x) + dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) :=
          dist_triangle _ _ _
      _ ≤ ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
          push_cast at h1
          have := sM_pos (S := walkSeq S n mw hmw hC) q.1
          nlinarith
  have hY1 : ‖Yb U (PairConcrete.aC S • A') ⟨x, μ, true⟩‖ ≤ ε := norm_Yb_le G hU _ hB _ hxX hx1X
  have hYν : ∀ ν, ν ≠ μ → ‖Yb U (PairConcrete.aC S • A') ⟨x, ν, false⟩‖ ≤ ε :=
    fun ν hν => norm_Yb_le G hU _ hB _ hxX (hyX ν hν)
  -- the bounds of `K` and `ψ` next to the bond
  set c := (S.L : ℝ) ^ 2 * γ₀ / sp S.L S.k q.1 ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit _ ν)‖ ≤ c := fun ν hν => by
    have hy := hyX ν hν
    have hP : PlaqIn (fineSet S Yt) ν μ (x - unit _ ν) := plaqIn_mono' hYt (plaqIn_swap (hI.2 ν hν).2)
    have h1 := (h _ (hYt hy.1)).1 ν μ hν hP
    rw [hcdef, le_div_iff₀ (by positivity)]
    calc ‖K ν μ (x - unit _ ν)‖ * sp S.L S.k q.1 ^ 2 ≤
          ‖K ν μ (x - unit _ ν)‖ * ((S.L : ℝ) ^ 2 * vectorBlockSpacing S (x - unit _ ν) ^ 2) :=
        mul_le_mul_of_nonneg_left (unit_sq_le hy.2 2) (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S (x - unit _ ν) ^ 2 * ‖K ν μ (x - unit _ ν)‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hψ : ‖ψ (x + unit _ μ)‖ ≤ c := by
    have h1 := (h _ (hYt hx1X.1)).2.2.1
    rw [hcdef, le_div_iff₀ (by positivity)]
    calc ‖ψ (x + unit _ μ)‖ * sp S.L S.k q.1 ^ 2 ≤
          ‖ψ (x + unit _ μ)‖ * ((S.L : ℝ) ^ 2 * vectorBlockSpacing S (x + unit _ μ) ^ 2) :=
        mul_le_mul_of_nonneg_left (unit_sq_le hx1X.2 2) (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S (x + unit _ μ) ^ 2 * ‖ψ (x + unit _ μ)‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hp : sp S.L S.k q.1 ^ 3 * ‖p μ x‖ ≤ (S.L : ℝ) ^ 3 * γ₀ := by
    have h1 := (h x (hYt hxX.1)).2.2.2.2 μ (isInteriorBond_mono hYt hI)
    calc sp S.L S.k q.1 ^ 3 * ‖p μ x‖ ≤ ((S.L : ℝ) ^ 3 * vectorBlockSpacing S x ^ 3) * ‖p μ x‖ :=
          mul_le_mul_of_nonneg_right (unit_sq_le hxX.2 3) (norm_nonneg _)
      _ = (S.L : ℝ) ^ 3 * (vectorBlockSpacing S x ^ 3 * ‖p μ x‖) := by ring
      _ ≤ (S.L : ℝ) ^ 3 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmain := norm_p''_le_loc G hU (PairConcrete.aC S • A') hε K ψ p hY1 hYν hc0 hK hψ (PairConcrete.aC S)
  rw [norm_aC] at hmain
  -- the sum
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have e : sp S.L S.k q.1 ^ 3 * (4 * ((SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) +
      (SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) = 30 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * γ₀) := by
    rw [hcdef, hsp]; field_simp; ring
  have hfin : 30 * ((S.L : ℝ) ^ (q.1 : ℕ) * ε) * ((S.L : ℝ) ^ 2 * γ₀) ≤ (S.L : ℝ) ^ 2 * γ₀ := by
    rw [hLjε]
    have : 30 * ((S.L : ℝ) ^ 2 * n') ≤ 1 := by linarith
    have h0 : 0 ≤ (S.L : ℝ) ^ 2 * γ₀ := by positivity
    nlinarith
  calc sp S.L S.k q.1 ^ 3 * ‖p μ x + (Ds2 (PairConcrete.aC S) U K μ x -
        Ds2 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) K μ x) +
      (D0 (PairConcrete.aC S) U ψ μ x - D0 (PairConcrete.aC S) (moveC U (PairConcrete.aC S • A')) ψ μ x)‖
      ≤ sp S.L S.k q.1 ^ 3 * (‖p μ x‖ + 4 * ((SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) +
          (SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = sp S.L S.k q.1 ^ 3 * ‖p μ x‖ + sp S.L S.k q.1 ^ 3 * (4 * ((SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) +
          (SequenceAverages.a0 S)⁻¹ * (6 * ε * c)) := by ring
    _ ≤ (S.L : ℝ) ^ 3 * γ₀ + (S.L : ℝ) ^ 2 * γ₀ := by rw [e]; linarith

end WalkFamilies
end CoreLean

end
