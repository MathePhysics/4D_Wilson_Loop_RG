/-
`lem:walk-units`(ii) for `ζE'u` in the frame (BALABAN_CORE.tex), with the trivial transports, at the scale `j(y)`:
`E'u = hG'K'(h)u`, `K'(h)u = h Δ'u - Δ'(hu)`.

* `Ncomm_supp_bd`: the commutator with `𝒩` of a form supported in `Δ(y')` is supported in `Δ(y')` and bounded by
  `4Na_{j'}^{-2}m₃Λ`;
* `commE_split`: `lem:walk-factor`(iv) (`comm_lap_divergence`) and `DeltaS_comm`: `K'(h)u` is the sum of
  `(h𝒩u - 𝒩(hu)) + D^*_𝐔((∂^*h)u)`, of `D_{𝐔,μ}(ψ_μu) = D^*_{𝐔,μ}(-Ad_{𝐔(·, · + e_μ)}(ψ_μu)(· + e_μ))`, and of
  `-(∂^*_μ∂^*_μh)T^-_μu`, sources supported in `Δ(y')`, `Δ(y') - e_μ`, `Δ(y') + e_μ`;
* `holder_Ep`: the nine pieces by `holder_src`.
-/
import CoreLean.WalkUnitsHS3
import CoreLean.WalkCommutators

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **The commutator with `𝒩`** of a form supported in `Δ(y')`: supported in `Δ(y')`, bounded by `4Na_{j'}^{-2}m₃Λ`. -/
lemma Ncomm_supp_bd {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : WBound T W) (h : Site (SequenceAverages.N0 T) → ℝ) {m3 : ℝ} (hm3 : 0 ≤ m3)
    {y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' →
      ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W lam x - Ncon T.toDomSeq W (hmul h lam) x = 0) ∧
    ∀ x, hs (((h x : ℝ) : ℂ) • Ncon T.toDomSeq W lam x - Ncon T.toDomSeq W (hmul h lam) x) ≤
      4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'))⁻¹ * (m3 * Λ) := by
  classical
  set j := (T.toDomSeq).sc y'
  set Bk := Blk T.toDomSeq j y'
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [Ncon_comm_eq]
    simp only [Ncon]
    have hzero : avgW T.toDomSeq W (bc T.toDomSeq x) (fun x' => (((h x - h x' : ℝ)) : ℂ) • lam x') = 0 := by
      rw [avgW_blk T.toDomSeq W (bc_mem_detB T x)]
      have : ∀ x'' ∈ Blk T.toDomSeq ((T.toDomSeq).sc (bc T.toDomSeq x)) (bc T.toDomSeq x),
          Ad (W (bc T.toDomSeq x) x'') ((((h x - h x'' : ℝ)) : ℂ) • lam x'') = 0 := by
        intro x'' hx''
        have hl : lam x'' = 0 := by
          refine hsupp x'' fun hm => hx ?_
          have h1 : bc T.toDomSeq x'' = y' := bc_of_mem_blk T.toDomSeq hy' hm
          have h2 : bc T.toDomSeq x'' = bc T.toDomSeq x := bc_of_mem_blk T.toDomSeq (bc_mem_detB T x) hx''
          have hm' := mem_blk_bc T x
          rw [← h2, h1] at hm'
          exact hm'
        rw [hl, smul_zero]; simp [Ad]
      rw [Finset.sum_eq_zero this, smul_zero]
    rw [hzero]; simp [Ad]
  · by_cases hx : x ∈ Bk
    · rw [Ncon_comm_eq]
      have hbx : bc T.toDomSeq x = y' := bc_of_mem_blk T.toDomSeq hy' hx
      have hsx : (T.toDomSeq).sc x = j := by show (T.toDomSeq).sc x = (T.toDomSeq).sc y'; rw [← hbx, sc_bc]
      refine (Ncon_bound T hW _ x).trans ?_
      rw [hbx, hsx]
      have hsum : ∑ x' ∈ Bk, hs2 ((((h x - h x' : ℝ)) : ℂ) • lam x') ≤ (Bk.card : ℝ) * (m3 * Λ) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun x' hx' => ?_
        rw [hs2_rsmul, ← hs_sq, mul_pow]
        have h1 : (h x - h x') ^ 2 ≤ m3 ^ 2 := by
          have := hh3 x hx x' hx'
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : hs (lam x') ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (hs_nonneg _) (hbd x') 2
        exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      have hcard : (Bk.card : ℝ) = (T.L : ℝ) ^ (4 * j) := card_Blk T hy'
      rw [hcard] at hsum
      have hp : (T.L : ℝ) ^ (4 * j) = ((T.L : ℝ) ^ (2 * j)) ^ 2 := by rw [← pow_mul]; ring_nf
      have hB : Real.sqrt (∑ x' ∈ Bk, hs2 ((((h x - h x' : ℝ)) : ℂ) • lam x')) ≤ (T.L : ℝ) ^ (2 * j) * (m3 * Λ) := by
        refine (Real.sqrt_le_sqrt hsum).trans (le_of_eq ?_)
        rw [hp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      calc 4 * N * ((T.L : ℝ) ^ (4 * j))⁻¹ * Real.sqrt (∑ x' ∈ Bk, hs2 ((((h x - h x' : ℝ)) : ℂ) • lam x'))
          ≤ 4 * N * ((T.L : ℝ) ^ (4 * j))⁻¹ * ((T.L : ℝ) ^ (2 * j) * (m3 * Λ)) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = _ := by
            rw [hp]
            field_simp
    · have h0 : ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W lam x - Ncon T.toDomSeq W (hmul h lam) x = 0 := by
        rw [Ncon_comm_eq]
        simp only [Ncon]
        have hzero : avgW T.toDomSeq W (bc T.toDomSeq x) (fun x' => (((h x - h x' : ℝ)) : ℂ) • lam x') = 0 := by
          rw [avgW_blk T.toDomSeq W (bc_mem_detB T x)]
          have : ∀ x'' ∈ Blk T.toDomSeq ((T.toDomSeq).sc (bc T.toDomSeq x)) (bc T.toDomSeq x),
              Ad (W (bc T.toDomSeq x) x'') ((((h x - h x'' : ℝ)) : ℂ) • lam x'') = 0 := by
            intro x'' hx''
            have hl : lam x'' = 0 := by
              refine hsupp x'' fun hm => hx ?_
              have h1 : bc T.toDomSeq x'' = y' := bc_of_mem_blk T.toDomSeq hy' hm
              have h2 : bc T.toDomSeq x'' = bc T.toDomSeq x := bc_of_mem_blk T.toDomSeq (bc_mem_detB T x) hx''
              have hm' := mem_blk_bc T x
              rw [← h2, h1] at hm'
              exact hm'
            rw [hl, smul_zero]; simp [Ad]
          rw [Finset.sum_eq_zero this, smul_zero]
        rw [hzero]; simp [Ad]
      rw [h0, SupportCont.hs_zero]
      positivity


set_option maxHeartbeats 6400000 in
/-- **`K'(h)u` as a sum of sources of the form `f + D^*g`** (`lem:walk-factor`(iv), `DeltaS_comm`). -/
lemma commE_split (U : Config N (SequenceAverages.N0 T))
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : Site (SequenceAverages.N0 T) → ℝ) (u : Site (SequenceAverages.N0 T) → Mat) :
    (fun x => commE T.toDomSeq U W h x u) =
      ((fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W u x - Ncon T.toDomSeq W (hmul h u) x) +
          Ds1L a1 U (fun μ => WalkCommutators.mulF (WalkCommutators.dbw 1 μ (fun z => ((h z : ℝ) : ℂ))) u)) +
        ∑ μ : Fin 4, (0 + Ds1L a1 U (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) μ
          (fun z => -Ad (U μ z) (WalkCommutators.mulF (WalkCommutators.shF (fun z' => z' - unit _ μ)
            (WalkCommutators.dfw 1 μ (fun z => ((h z : ℝ) : ℂ)))) u (z + unit _ μ))))) +
        ∑ μ : Fin 4, ((fun z => -(WalkCommutators.dbw 1 μ (WalkCommutators.dbw 1 μ (fun z => ((h z : ℝ) : ℂ))) z •
          (WalkCommutators.sBw U μ).T u z)) + Ds1L a1 U 0) := by
  funext x
  have hL : ((h x : ℝ) : ℂ) • Lap 1 U u x - Lap 1 U (hmul h u) x = _ :=
    WalkCommutators.comm_lap_divergence 1 U (fun z => ((h z : ℝ) : ℂ)) u x
  have hD : ∀ μ, Ds1L a1 U (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) μ
      (fun z => -Ad (U μ z) (WalkCommutators.mulF (WalkCommutators.shF (fun z' => z' - unit _ μ)
        (WalkCommutators.dfw 1 μ (fun z => ((h z : ℝ) : ℂ)))) u (z + unit _ μ)))) =
      Dfw 1 U μ (WalkCommutators.mulF (WalkCommutators.shF (fun z' => z' - unit _ μ)
        (WalkCommutators.dfw 1 μ (fun z => ((h z : ℝ) : ℂ)))) u) := fun μ => by
    rw [Ds1L_single, Dfw_eq_Dbw T]
  have hD1 : Ds1L a1 U (fun μ => WalkCommutators.mulF (WalkCommutators.dbw 1 μ (fun z => ((h z : ℝ) : ℂ))) u) x =
      ∑ μ, Dbw 1 U μ (WalkCommutators.mulF (WalkCommutators.dbw 1 μ (fun z => ((h z : ℝ) : ℂ))) u) x := by
    simp only [Ds1L_apply, Ds1, a1, Complex.ofReal_one]
  simp only [commE]
  rw [DeltaS_comm, hL]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, map_zero, add_zero, zero_add, hD, hD1]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

set_option maxHeartbeats 25600000 in
/-- **`lem:walk-units`(ii), `‖ζE'u‖^{(j)}_β`** in the frame, at the scale `j = j(y)`, with the trivial transports. -/
theorem holder_Ep_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (C : Set (Site (SequenceAverages.N0 T))) (hm20 : 0 ≤ m2)
    (hm2 : ∀ μ, ∀ z ∈ C, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hDom : ∀ x ∉ C, lam x = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (fun x => commE T.toDomSeq (cfgX X) W h x lam)) x) ≤
      QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'))⁻¹ * (m3 * Λ)) (m1 * Λ))) +
        ((∑ _μ : Fin 4, QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' 0 (2 * (m1 * Λ))))) +
        (∑ _μ : Fin 4, QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (m2 * (2 * Λ)) 0)))) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have haj : 0 < aj := by positivity
  set U := cfgX X
  set hC : Site (SequenceAverages.N0 T) → ℂ := fun z => ((h z : ℝ) : ℂ)
  -- the function `ζh`
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h x
  have hζ1s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by
    simp only [ζ1, hζs x hx, zero_mul]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith [hζb x, hh1 x, abs_nonneg (ζ x), abs_nonneg (h x)]
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    simp only [ζ1]
    have e : ζ x * h x - ζ x' * h x' = (ζ x - ζ x') * h x + ζ x' * (h x - h x') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ζ x - ζ x'| * |h x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
    have hdβ : (Blocks.d1 x x' : ℝ) ≤ aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      le_mul_rpow_div (Nat.cast_nonneg _) haj hd hβ0 hβ1.le
    have h2 : |ζ x'| * |h x - h x'| ≤ Zi * (m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) :=
      mul_le_mul (hζb x') ((hhl x x').trans (mul_le_mul_of_nonneg_left hdβ hm10)) (abs_nonneg _) hZi
    nlinarith
  have hZ1 : 0 ≤ Zβ + Zi * m1 * aj := by positivity
  -- the pieces
  set fN : Site (SequenceAverages.N0 T) → Mat :=
    fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W lam x - Ncon T.toDomSeq W (hmul h lam) x with hfN
  set g1 : Fin 4 → Site (SequenceAverages.N0 T) → Mat :=
    fun μ => WalkCommutators.mulF (WalkCommutators.dbw 1 μ hC) lam with hg1
  set gμ : Fin 4 → Fin 4 → Site (SequenceAverages.N0 T) → Mat := fun μ =>
    Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) μ
      (fun z => -Ad (U μ z) (WalkCommutators.mulF (WalkCommutators.shF (fun z' => z' - unit _ μ)
        (WalkCommutators.dfw 1 μ hC)) lam (z + unit _ μ))) with hgμ
  set fμ : Fin 4 → Site (SequenceAverages.N0 T) → Mat := fun μ =>
    fun z => -(WalkCommutators.dbw 1 μ (WalkCommutators.dbw 1 μ hC) z • (WalkCommutators.sBw U μ).T lam z) with hfμ
  have hsplit := commE_split U W h lam
  -- the bounds of the coefficients
  have hdb : ∀ μ z, ‖WalkCommutators.dbw 1 μ hC z‖ ≤ m1 := fun μ z => by
    simp only [WalkCommutators.dbw, WalkCommutators.dF, inv_one, one_mul, hC]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hm1 μ z).2
  have hdf : ∀ μ z, ‖WalkCommutators.shF (fun z' => z' - unit _ μ) (WalkCommutators.dfw 1 μ hC) (z + unit _ μ)‖ ≤ m1 :=
    fun μ z => by
      simp only [WalkCommutators.shF, WalkCommutators.dfw, WalkCommutators.dF, inv_one, one_mul, hC,
        add_sub_cancel_right, sub_add_cancel]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hm1 μ z).1
  have hdd : ∀ μ z, z - unit _ μ ∈ C →
      ‖WalkCommutators.dbw 1 μ (WalkCommutators.dbw 1 μ hC) z‖ ≤ m2 := fun μ z hz => by
    simp only [WalkCommutators.dbw, WalkCommutators.dF, inv_one, one_mul, hC]
    have e : ((h (z - unit _ μ - unit _ μ) : ℝ) : ℂ) - ((h (z - unit _ μ) : ℝ) : ℂ) -
        (((h (z - unit _ μ) : ℝ) : ℂ) - ((h z : ℝ) : ℂ)) =
        (((h (z - unit _ μ + unit _ μ) + h (z - unit _ μ - unit _ μ) - 2 * h (z - unit _ μ) : ℝ)) : ℂ) := by
      rw [sub_add_cancel]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hm2 μ (z - unit _ μ) hz
  -- the split of the form
  have hsplit2 : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        hmul h (Gp' T.toDomSeq U W ΩD (fun x => commE T.toDomSeq U W h x lam)) x) =
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq U W ΩD (fN + Ds1L a1 U g1) x +
        ((∑ μ : Fin 4, ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq U W ΩD (0 + Ds1L a1 U (gμ μ)) x) +
        ∑ μ : Fin 4, ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq U W ΩD (fμ μ + Ds1L a1 U 0) x)) := by
    funext _ x
    rw [hsplit, map_add, map_add, map_sum, map_sum]
    simp only [hmul, Pi.add_apply, Finset.sum_apply, ζ1]
    push_cast
    simp only [smul_add, Finset.smul_sum, mul_smul]
    abel
  rw [hsplit2]
  refine (holderNorm_add_le' _ _).trans (add_le_add ?_ ((holderNorm_add_le' _ _).trans (add_le_add ?_ ?_)))
  · -- the piece in `Δ(y')`
    obtain ⟨hNs, hNb⟩ := Ncomm_supp_bd H.hW h hm3 hy' hh3 hΛ hsupp hbd
    refine holder_src H hy' (v := 0) (fun z => by rw [add_zero, dinf_self'' T z]; omega)
      (by simp only [sub_zero, T.dF_self]; positivity) (by positivity) (by positivity)
      (fun x hx => by rw [add_zero] at hx; exact hNs x hx) (fun μ x hx => ?_) hNb (fun μ x => ?_)
      hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
    · rw [add_zero] at hx
      simp only [hg1, WalkCommutators.mulF, hsupp x hx, smul_zero]
    · simp only [hg1, WalkCommutators.mulF]
      rw [RegularAverages.hs_smul]
      exact mul_le_mul (hdb μ x) (hbd x) (hs_nonneg _) hm10
  · -- the pieces `D^*_{𝐔,μ}(-Ad_𝐔(ψ_μλ)(· + e_μ))`
    refine (SFBounds.holderNorm_sum_le T _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    refine holder_src H hy' (v := unit _ μ) (fun z => by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T z μ)
      (by rw [T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' μ).2) le_rfl (by positivity)
      (fun x _ => rfl) (fun ν x hx => ?_) (fun x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl)
      (fun ν x => ?_) hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
    · rcases eq_or_ne ν μ with rfl | hne
      · simp only [hgμ, Pi.single_eq_same, WalkCommutators.mulF, hsupp _ hx, smul_zero]
        simp [Ad]
      · simp only [hgμ, Pi.single_eq_of_ne hne, Pi.zero_apply]
    · rcases eq_or_ne ν μ with rfl | hne
      · simp only [hgμ, Pi.single_eq_same, WalkCommutators.mulF]
        rw [SupportCont.hs_neg]
        refine (H.hs_Ad_fw ν x _).trans ?_
        rw [RegularAverages.hs_smul]
        have := mul_le_mul (hdf ν x) (hbd (x + unit _ ν)) (hs_nonneg _) hm10
        linarith
      · simp only [hgμ, Pi.single_eq_of_ne hne, Pi.zero_apply, RegularAverages.hs_zero']
        positivity
  · -- the pieces `-(∂^*_μ∂^*_μh)T^-_μλ`
    refine (SFBounds.holderNorm_sum_le T _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    refine holder_src H hy' (v := -unit _ μ) (fun z => ?_) ?_ (by positivity) le_rfl
      (fun x hx => ?_) (fun ν x _ => rfl) (fun x => ?_)
      (fun ν x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl) hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
    · rw [← sub_eq_add_neg, dinf_comm]; exact dinf_sub_unit z μ
    · rw [sub_neg_eq_add, T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' μ).1
    · rw [← sub_eq_add_neg] at hx
      simp only [hfμ, WalkCommutators.Shift.T, WalkCommutators.sBw, hsupp _ hx]
      simp [Ad]
    · simp only [hfμ, WalkCommutators.Shift.T, WalkCommutators.sBw]
      rw [SupportCont.hs_neg, RegularAverages.hs_smul]
      have hinv : U.val ⟨x, μ, false⟩ = (U μ (x - unit _ μ))⁻¹ := rfl
      rw [hinv]
      have hT : hs (Ad (U μ (x - unit _ μ))⁻¹ (lam (x - unit _ μ))) ≤ 2 * Λ :=
        (H.hs_Ad_bw μ (x - unit _ μ) _).trans (by linarith [hbd (x - unit _ μ)])
      by_cases hx : x - unit _ μ ∈ C
      · exact mul_le_mul (hdd μ x hx) hT (hs_nonneg _) hm20
      · rw [hDom _ hx]
        simp only [Ad, mul_zero, zero_mul, RegularAverages.hs_zero']
        positivity

/-- The transposed commutator factor with a global second cutoff bound. -/
theorem holder_Ep {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (fun x => commE T.toDomSeq (cfgX X) W h x lam)) x) ≤
      QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'))⁻¹ * (m3 * Λ)) (m1 * Λ))) +
        ((∑ _μ : Fin 4, QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' 0 (2 * (m1 * Λ))))) +
        (∑ _μ : Fin 4, QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (m2 * (2 * Λ)) 0)))) :=
  holder_Ep_on H h hh1 hm1 hhl Set.univ ((abs_nonneg _).trans (hm2 0 y))
    (fun μ z _ => hm2 μ z) hm3 hy' hh3 hΛ hsupp (fun x hx => (hx (Set.mem_univ x)).elim)
    hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm

end Frame

end WalkLocal
end CoreLean

end
