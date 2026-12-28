module

public import CoreLean.RetainedUnitLatticeCurBound

@[expose] public section

/-! # `thm:unit-lattice`(ii), (E2): the bound of `𝐆^{(2)}` on the fields of the coordinates

`B̃(y, x)` depends on the form only through its restriction to the bonds of the block `B(y)` (`bFun_local`), the
blocks of distinct `y ∈ T^{(n+1)}` are disjoint (`blockDec_bijective`), and on a block where the background is gauge
equivalent to a small field `e^{iA}`, `‖B̃_V(y, x)B‖ ≤ (4h + 2¹⁶h)‖1_{B(y)}B‖` (`Btil_compare` and the path sums of
`B̃ = B̄` at `id`). Hence `|𝐆^{(2)}(B, B')| ≤ (2h + 1)⁴C_B²(Σ_b‖B(b)‖)(Σ_b‖B'(b)‖)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage
open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Generic

variable {n : ℕ} [NeZero n]

/-- `‖B(γ)‖ ≤ |γ|‖B‖`. -/
lemma norm_BsumL_le (γ : List (Bond n)) (X : Fin 4 → Site n → Mat) :
    ‖BsumL (N := N) γ X‖ ≤ γ.length * ‖X‖ := by
  induction γ with
  | nil => simp [BsumL]
  | cons b γ ih =>
    rw [BsumL_cons, ContinuousLinearMap.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm ((γ.length : ℝ) * ‖X‖)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    have hev : ∀ μ z, ‖X μ z‖ ≤ ‖X‖ := fun μ z => (norm_le_pi_norm (X μ) z).trans (norm_le_pi_norm X μ)
    unfold bondL
    split_ifs
    · exact hev _ _
    · rw [ContinuousLinearMap.neg_apply, norm_neg]; exact hev _ _

/-- **`B̃` at `id`**: `‖B̄(y, x)X‖ ≤ 4h‖X‖`, the mean of the sums along paths of at most `4h` bonds. -/
lemma norm_Btil_oneC_le (y : Site n) (h : ℕ) (x : Pts h) (X : Form1 N n) :
    ‖Btil (oneC (N := N)) y h x X‖ ≤ 4 * h * ‖X‖ := by
  rw [Btil_oneC, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, norm_smul]
  have hn0 : (0 : ℝ) < nG h x := by exact_mod_cast card_ords_pos (offP h x)
  have hterm : ∀ i : Fin (nG h x), ‖bsG (N := N) y h x i X‖ ≤ 4 * h * ‖X‖ := fun i => by
    refine (norm_BsumL_le _ X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast BlockHolonomies.length_stair_le y (offP_inM h x) (ordG_perm h x (enumG h x i))
  calc ‖((nG h x : ℂ))⁻¹‖ * ‖∑ i, bsG (N := N) y h x i X‖
      ≤ ‖((nG h x : ℂ))⁻¹‖ * ∑ _i : Fin (nG h x), 4 * h * ‖X‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i))
          (norm_nonneg _)
    _ = 4 * h * ‖X‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_inv, Complex.norm_natCast]
        field_simp

/-- `B̃(w, x)` sees only the bonds of the block of `w`. -/
lemma Btil_restP {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n) (x : Pts h) (B : Form1 N n) :
    Btil V w h x B = Btil V w h x (restP (Bm w h) B) := by
  rw [Btil_eq_fderiv_bFun, fderiv_restP' _ (Bm w h) (bFun_local hn V w x)]

/-- **`B̃` on a block gauge equivalent to a small field**: `‖B̃_V(w, x)B‖ ≤ (4h + 2¹⁶h)‖1_{B(w)}B‖`. -/
theorem norm_Btil_gauged_le {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 2 ≤ n) (V : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (w : Site n) (x : Pts h) (A : Form1 N n)
    (hgauge : ∀ μ z, Bm w h z → Bm w h (z + unit n μ) → V.gauge u μ z = moveC (oneC (N := N)) A μ z)
    (hA : ‖A‖ ≤ 1 / (2 ^ 17 * h)) (B : Form1 N n) :
    ‖Btil V w h x B‖ ≤ (4 * h + 2 ^ 16 * h) * ‖restP (Bm w h) B‖ := by
  have hl : (0 : ℝ) < h := by exact_mod_cast hh
  set B' := restP (Bm w h) B with hB'
  have hloc : Btil V w h x B = Btil V w h x B' := Btil_restP hn V w x B
  have hcmp := Btil_compare hh hn V u hu w x A hgauge hA B'
  have hAd : ‖Ad (u w) (Btil V w h x B')‖ = ‖Btil V w h x B'‖ := SupportCont.opNorm_Ad_unitary (hu w) _
  have hAdF : ‖AdF u B'‖ = ‖B'‖ := norm_AdF_unitary hu B'
  have hres : ‖restP (Bm w h) (AdF u B')‖ ≤ ‖B'‖ := by
    refine norm_restP_le _ _ (norm_nonneg _) fun ρ z _ _ => ?_
    exact ((norm_le_pi_norm (AdF u B' ρ) z).trans (norm_le_pi_norm (AdF u B') ρ)).trans hAdF.le
  have hone := norm_Btil_oneC_le w h x (AdF u B')
  rw [hAdF] at hone
  have hsmall : 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * ‖A‖ ≤ 2 ^ 16 * h := by
    have h1 : 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * ‖A‖ ≤ 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * (1 / (2 ^ 17 * h)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h2 : 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * (1 / (2 ^ 17 * h)) = 2 ^ 16 * h := by field_simp; ring
    linarith
  rw [hloc, ← hAd]
  calc ‖Ad (u w) (Btil V w h x B')‖
      ≤ ‖Btil (oneC (N := N)) w h x (AdF u B')‖ +
          ‖Btil (oneC (N := N)) w h x (AdF u B') - Ad (u w) (Btil V w h x B')‖ := by
        have := norm_sub_le (Btil (oneC (N := N)) w h x (AdF u B'))
          (Btil (oneC (N := N)) w h x (AdF u B') - Ad (u w) (Btil V w h x B'))
        rwa [sub_sub_cancel] at this
    _ ≤ 4 * h * ‖B'‖ + 8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * ‖restP (Bm w h) (AdF u B')‖ := add_le_add hone hcmp
    _ ≤ 4 * h * ‖B'‖ + 2 ^ 16 * h * ‖B'‖ := by
        refine add_le_add le_rfl ?_
        calc 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * ‖A‖ * ‖restP (Bm w h) (AdF u B')‖
            ≤ 8 * (2 ^ 15 * (h : ℝ)) ^ 2 * ‖A‖ * ‖B'‖ :=
              mul_le_mul_of_nonneg_left hres (by positivity)
          _ ≤ 2 ^ 16 * h * ‖B'‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    _ = (4 * h + 2 ^ 16 * h) * ‖B'‖ := by ring

end Generic

section Blocks

/-- **The blocks are disjoint**: `Σ_{y ∈ T^{(j+1)}}‖1_{B(y)}B‖ ≤ Σ_b‖B(b)‖`. -/
lemma sum_norm_restP_blocks_le {h m k j : ℕ} (hj : j < k) (B : Form1 N (nn h m k j)) :
    ∑ y : Site (nn h m k (j + 1)), ‖restP (Bm (up h m k j y) h) B‖ ≤
      ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ := by
  set g : Site (nn h m k (j + 1)) → ℝ := fun y =>
    ∑ ρ : Fin 4, ∑ x : Pts h, ‖B ρ (ofs (up h m k j y) (offP h x))‖ with hg
  have hy : ∀ y, ‖restP (Bm (up h m k j y) h) B‖ ≤ g y := fun y => by
    refine norm_restP_le _ _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun ρ z hz _ => ?_
    obtain ⟨x, hx⟩ := exists_offP hz
    have hzx : z = ofs (up h m k j y) (offP h x) := by rw [hx, CoreLean.StraightExtension.ofs_rep]
    rw [hzx]
    calc ‖B ρ (ofs (up h m k j y) (offP h x))‖
        ≤ ∑ x' : Pts h, ‖B ρ (ofs (up h m k j y) (offP h x'))‖ :=
          Finset.single_le_sum (f := fun x' => ‖B ρ (ofs (up h m k j y) (offP h x'))‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
      _ ≤ g y := Finset.single_le_sum (f := fun ρ' => ∑ x' : Pts h, ‖B ρ' (ofs (up h m k j y) (offP h x'))‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ρ)
  have htot : ∑ y, g y = ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ := by
    rw [Fintype.sum_prod_type]
    simp only [hg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Fintype.sum_prod_type' (fun y x => ‖B ρ (ofs (up h m k j y) (offP h x))‖)]
    exact (blockDec_bijective h m k j hj).sum_comp (fun z => ‖B ρ z‖)
  exact (Finset.sum_le_sum fun y _ => hy y).trans htot.le

open Classical in
/-- **`𝐆^{(2)}` under a bound of `B̃` on the blocks**: if `‖B̃_V(y, x)B‖ ≤ C‖1_{B(y)}B‖` and the same for `B'`, then
`|𝐆^{(2)}(B, B')| ≤ |Pts|C²(Σ_b‖B(b)‖)(Σ_b‖B'(b)‖)`. -/
theorem norm_G2bil_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ y x, ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x B‖ ≤ C * ‖restP (Bm (up (hS S) S.mT S.k n y) (hS S)) B‖)
    (hB' : ∀ y x, ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x B'‖ ≤
      C * ‖restP (Bm (up (hS S) S.mT S.k n y) (hS S)) B'‖) :
    ‖G2bil S n V B B'‖ ≤ Fintype.card (Pts (hS S)) * C ^ 2 *
      ((∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖) *
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B' b.1 b.2‖) := by
  set a : Site (nn (hS S) S.mT S.k (n + 1)) → ℝ := fun y => ‖restP (Bm (up (hS S) S.mT S.k n y) (hS S)) B‖
  set a' : Site (nn (hS S) S.mT S.k (n + 1)) → ℝ := fun y => ‖restP (Bm (up (hS S) S.mT S.k n y) (hS S)) B'‖
  have ha0 : ∀ y, 0 ≤ a y := fun y => norm_nonneg _
  have ha0' : ∀ y, 0 ≤ a' y := fun y => norm_nonneg _
  have hterm : ∀ y x, ‖ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x B *
      Btil V (up (hS S) S.mT S.k n y) (hS S) x B')‖ ≤ C ^ 2 * (a y * a' y) := fun y x => by
    refine (norm_ntr_le_mul _ _).trans ?_
    calc ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x B‖ * ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x B'‖
        ≤ (C * a y) * (C * a' y) := mul_le_mul (hB y x) (hB' y x) (norm_nonneg _) (by positivity)
      _ = C ^ 2 * (a y * a' y) := by ring
  have hsumA := sum_norm_restP_blocks_le hn B
  have hsumA' := sum_norm_restP_blocks_le hn B'
  have hprod : ∑ y, a y * a' y ≤ (∑ y, a y) * ∑ y, a' y := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ha0 y)
    exact Finset.single_le_sum (f := a') (fun y _ => ha0' y) (Finset.mem_univ y)
  unfold G2bil
  calc ‖∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
          levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
        ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => offP (hS S) x ≠ 0),
          ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x B * Btil V (up (hS S) S.mT S.k n y) (hS S) x B')‖
      ≤ ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
          levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
        ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => offP (hS S) x ≠ 0), C ^ 2 * (a y * a' y) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hterm y x))
    _ ≤ ∑ y : Site (nn (hS S) S.mT S.k (n + 1)), ∑ _x : Pts (hS S), C ^ 2 * (a y * a' y) := by
        refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by have := ha0 y; have := ha0' y; positivity).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ => Finset.sum_nonneg fun _ _ => by have := ha0 y; have := ha0' y; positivity
    _ = Fintype.card (Pts (hS S)) * C ^ 2 * ∑ y, a y * a' y := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ Fintype.card (Pts (hS S)) * C ^ 2 * ((∑ y, a y) * ∑ y, a' y) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hsumA hsumA' (Finset.sum_nonneg fun y _ => ha0' y)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)

end Blocks

section Background

variable {G : GaugeGroup N} (hG : G.LieInput)

open SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse

omit [NeZero N] in
include hG in
/-- **The gauge of the enlarged box of a point near `Ω_{n+1}` at the background**: for `y` within `(2h + 1)a_n` of a
point of `Ω_{n+1}` there are a unitary `u` and `A` with `‖A‖ ≤ (π/2)√N(6h + 5)·2α₀` such that `V^{(n)}` in the gauge
`u` is `e^{iA}` on the bonds of the enlarged box of `y` (the argument of `pair_gauge_step`, which uses only the point
`y = c₋` and a point of `Ω_{n+1}` within `(2h + 1)a_n`). -/
theorem near_gauge_step [NeZero N] (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ (S : SeqDom) {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ {n : ℕ}, n < S.k → 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n →
      Real.sqrt N * (6 * hS S + 5) * (2 * α₀) ≤ rA →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (Y : Tor (ellT S.L S.mT)) (κ : Fin 4), Y ∈ S.Ω (n + 1) →
        dist (RetainedGauge.levelPoint S n y) Y ≤ (2 * (hS S : ℝ) + 1) * sp S.L S.k n →
      ∃ (u : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A : Form1 N (nn (hS S) S.mT S.k n)),
        (∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
        (∀ ρ w, InE y (hS S) κ w → InE y (hS S) κ (w + unit _ ρ) →
          (RetainedGauge.averaged S U n).gauge u ρ w = AverageHolo.moveC (RelativeAverage.oneC (N := N)) A ρ w) ∧
        ‖A‖ ≤ Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)) := by
  classical
  obtain ⟨rA, hrA, hax⟩ := enlarged_axial_gauge G hGc
  refine ⟨rA, hrA, ?_⟩
  intro S U α₀ ε ε₂ hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 n hn hn8 hr y Y κ hY hdY
  set V := RetainedGauge.averaged S U n with hV
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hh0 : (0 : ℝ) ≤ hS S := Nat.cast_nonneg _
  have hspL : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast SequenceAverages.L_eq S
    unfold sp; rw [pow_succ, ← hL]; ring
  have hnear : ∀ m : Fin 4 → ℤ, (∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
      dist (RetainedGauge.levelPoint S n (LatticePaths.ofs y m)) Y ≤ (5 * (hS S : ℝ) + 3) * sp S.L S.k n := by
    intro m hm
    have h1 := dist_ofs_le S hn.le y m (by positivity) hm
    have ht := dist_triangle (RetainedGauge.levelPoint S n (LatticePaths.ofs y m))
      (RetainedGauge.levelPoint S n y) Y
    nlinarith
  have hboxm : ∀ m : Fin 4 → ℤ, LatticePaths.InBox (loE (hS S)) (hiE (hS S) κ) m →
      ∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2 := by
    intro m hm σ
    have h1 := hm σ
    simp only [loE, hiE] at h1
    rw [abs_le]
    have h2 : -(3 * (hS S : ℤ) + 2) ≤ m σ ∧ m σ ≤ 3 * (hS S : ℤ) + 2 := by
      split_ifs at h1 <;> constructor <;> omega
    constructor <;> exact_mod_cast (by first | exact h2.1 | exact h2.2)
  have hGbond : ∀ m : Fin 4 → ℤ, (∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
      ∀ ρ, V ρ (LatticePaths.ofs y m) ∈ G.carrier := by
    intro m hm ρ
    have hin : RetainedGauge.levelPoint S n (LatticePaths.ofs y m) ∈ S.Ω n :=
      near_in_Ωn S hRM5 hn hY (by rw [hspL]; nlinarith [hnear m hm])
    exact RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG U hReg2 hU hα₀ hαε₂ hRM4 hn.le
      _ ρ (Or.inl hin)
  have hplaq : ∀ μ' ν' x, LatticePaths.PlaqIn (LatticePaths.boxR y (loE (hS S)) (hiE (hS S) κ)) μ' ν' x →
      hs (((plaq (gExt G V) μ' ν' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 2 * α₀ := by
    intro μ' ν' x hP
    obtain ⟨m0, hm0, e0⟩ := hP.1
    obtain ⟨m1, hm1, e1⟩ := hP.2.1
    obtain ⟨m2, hm2, e2⟩ := hP.2.2.1
    have g1 : V μ' x ∈ G.carrier := by rw [e0]; exact hGbond m0 (hboxm m0 hm0) μ'
    have g2 : V ν' (x + unit _ μ') ∈ G.carrier := by rw [e1]; exact hGbond m1 (hboxm m1 hm1) ν'
    have g3 : V μ' (x + unit _ ν') ∈ G.carrier := by rw [e2]; exact hGbond m2 (hboxm m2 hm2) μ'
    have g4 : V ν' x ∈ G.carrier := by rw [e0]; exact hGbond m0 (hboxm m0 hm0) ν'
    rw [gExt_plaq_eq V μ' ν' x g1 g2 g3 g4, e0]
    refine near_plaq hG S hReg (regularNear_of_regularField hG n hα₀ hU) hα₀ hαε hRM5 hn _ hY ?_ μ' ν'
    rw [hspL]
    nlinarith [hnear m0 (hboxm m0 hm0)]
  obtain ⟨A, hA, huG, -⟩ := hax (gExt G V) (gExt_isG G V) y κ (2 * α₀) hn8 (by positivity) hplaq hr
  set A' : Form1 N (nn (hS S) S.mT S.k n) := fun ρ z =>
    if InE y (hS S) κ z ∧ InE y (hS S) κ (z + unit _ ρ) then A ρ z else 0 with hA'
  refine ⟨axialUE (gExt G V) y (hS S), A', fun z => G.unitary _ (huG z), ?_, ?_⟩
  · intro ρ w hw hw'
    obtain ⟨-, -, he⟩ := hA ρ w hw hw'
    have hVw : V ρ w ∈ G.carrier := by
      have e := StraightExtension.ofs_rep y (hS S + 1) w
      rw [← e]
      exact hGbond _ (hboxm _ hw) ρ
    have hgauge : V.gauge (axialUE (gExt G V) y (hS S)) ρ w =
        (gExt G V).gauge (axialUE (gExt G V) y (hS S)) ρ w := by
      simp only [Config.gauge, gExt_eq hVw]
    rw [hgauge, he]
    simp [AverageHolo.moveC, RelativeAverage.oneC, hA', hw, hw']
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
    simp only [hA']
    split_ifs with hz
    · exact (hA ρ z hz.1 hz.2).2.1
    · simp only [norm_zero]; positivity

omit [NeZero N] in
include hG in
/-- **The bound of `B̃` at the background**: for `U` regular with the constant `α₀ ≤ c₀` and `B` vanishing off `𝖻(𝒪)`,
`‖B̃_{V^{(n)}}(y, x)B‖ ≤ (4h + 2¹⁶h)‖1_{B(y)}B‖` for every block. If the block of `y` contains a bond of `𝖻(𝒪)`, an end of
that bond is a point of `Ω_{n+1}` within `ha_n` of `y`, and the gauge of `near_gauge_step` applies; otherwise
`B̃(y, x)B = 0` (`Btil_zero_of_block`). The number `c₀` depends on `L` and `G` only. -/
theorem Btil_bound_step [NeZero N] (hGc : IsClosed G.mats) (h : ℕ) (hh1 : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ {n : ℕ}, n < S.k → 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n → α₀ ≤ c₀ →
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil (RetainedGauge.averaged S U n) (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        (4 * hS S + 2 ^ 16 * hS S) * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
  classical
  obtain ⟨rA, hrA, hng⟩ := near_gauge_step hG hGc
  set K₀ : ℝ := Real.sqrt N * (6 * h + 5) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  set m : ℝ := 1 / (2 ^ 17 * h) with hm
  have hm0 : 0 < m := by positivity
  refine ⟨min (rA / (2 * K₀ + 1)) (m / (Real.pi * K₀ + 1)), by positivity, ?_⟩
  intro S hSh U α₀ ε ε₂ hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 n hn hn8 hαc B hB0 w x
  subst hSh
  set V := RetainedGauge.averaged S U n with hV
  have hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  have hR0 : 0 ≤ (4 * (hS S : ℝ) + 2 ^ 16 * hS S) * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
    positivity
  by_cases hblk : ∃ ρ z, Bm (up (hS S) S.mT S.k n w) (hS S) z ∧
      Bm (up (hS S) S.mT S.k n w) (hS S) (z + unit _ ρ) ∧ (ρ, z) ∈ bO S n
  · obtain ⟨ρ, z, hz1, hz2, hzb⟩ := hblk
    set y := up (hS S) S.mT S.k n w with hy
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
    have hBmb : ∀ z', Bm y (hS S) z' → ∀ σ, |((rep y (hS S) z' σ : ℤ) : ℝ)| ≤ (hS S : ℝ) := by
      intro z' hz' σ
      have h1 := hz' σ
      rw [abs_le]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hpt : ∃ Y ∈ S.Ω (n + 1), dist (RetainedGauge.levelPoint S n y) Y ≤ (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
      have hzb' : RetainedGauge.levelPoint S n z ∈ S.Ω (n + 1) ∨
          RetainedGauge.levelPoint S n (z + unit _ ρ) ∈ S.Ω (n + 1) := hzb
      have hd : ∀ z', Bm y (hS S) z' →
          dist (RetainedGauge.levelPoint S n y) (RetainedGauge.levelPoint S n z') ≤
            (2 * (hS S : ℝ) + 1) * sp S.L S.k n := fun z' hz' => by
        have h1 := dist_ofs_le S hn.le y (rep y (hS S) z') (Nat.cast_nonneg _) (hBmb z' hz')
        rw [StraightExtension.ofs_rep, dist_comm] at h1
        nlinarith
      rcases hzb' with h1 | h1
      · exact ⟨_, h1, hd z hz1⟩
      · exact ⟨_, h1, hd _ hz2⟩
    obtain ⟨Y, hY, hdY⟩ := hpt
    have hαr : α₀ ≤ rA / (2 * K₀ + 1) := hαc.trans (min_le_left _ _)
    have hαm : α₀ ≤ m / (Real.pi * K₀ + 1) := hαc.trans (min_le_right _ _)
    have hr : Real.sqrt N * (6 * hS S + 5) * (2 * α₀) ≤ rA := by
      have e := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀ + 1)).1 hαr
      rw [← hK₀]
      nlinarith
    obtain ⟨u, A, hu, hgauge, hA⟩ := hng S hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hn8 hr y Y 0 hY hdY
    have hAm : ‖A‖ ≤ 1 / (2 ^ 17 * hS S) := by
      have e := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * K₀ + 1)).1 hαm
      have : Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)) ≤ m := by
        rw [← hK₀]
        nlinarith [Real.pi_pos]
      exact hA.trans this
    exact norm_Btil_gauged_le hh1 hn2 V u hu y x A
      (fun μ z' hz' hz'' => hgauge μ z' (inE_of_bm hn8 0 hz') (inE_of_bm hn8 0 hz'')) hAm B
  · rw [Btil_zero_of_block hn2 V (up (hS S) S.mT S.k n w) x B
      (fun ρ z h1 h2 => hB0 ρ z (fun hb => hblk ⟨ρ, z, h1, h2, hb⟩)), norm_zero]
    exact hR0

end Background

section Fields

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **(E2), `𝐆^{(2)}` on the fields of the coordinates, for two fields vanishing off `𝖻(𝒪)`**: if
`‖B̃_V(y, x)B‖ ≤ C‖1_{B(y)}B‖` for the forms vanishing off `𝖻(𝒪)`, and `Cδ_{b_i}e_{a_i}`, `Cδ_{b_j}e_{a_j}` vanish off
`𝖻(𝒪)`, then with `K₁ = 1 + 16L³/r₀` and any `θ ≥ 0`,
`|𝐆^{(2)}(Cδ_{b_i}e_{a_i}, Cδ_{b_j}e_{a_j})| ≤ |Pts|C²K₁²N·e^{6(3h+1)θ}e^{−θ|b_i − b_j|_∞}`. -/
theorem G2bil_fld_bound_of_supp (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) {C : ℝ} (hC : 0 ≤ C)
    (hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        C * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ)
    (hs : ∀ ν z, (ν, z) ∉ bO S n → σ.Cmap (fld hG S n σ Λ i) ν z = 0)
    (hs' : ∀ ν z, (ν, z) ∉ bO S n → σ.Cmap (fld hG S n σ Λ i') ν z = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖G2bil S n σ.Vref (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i'))‖ ≤
      Fintype.card (Pts (hS S)) * C ^ 2 * ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) *
        Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  have hr0 := r0_pos (h := hS S) hrM
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; unfold Lr; positivity
  have hRHS0 : 0 ≤ Fintype.card (Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
      Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by positivity
  by_cases hfar : 6 * (3 * hS S + 1) < Blocks.dinf i.1.1.2 i'.1.1.2
  · rw [G2bil_fld_far hG S n hn hh hm hrM σ σ.Vref Λ i i' hfar, norm_zero]
    exact hRHS0
  · have hl1 : ∀ i₀ : Idx hG S n σ Λ,
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i₀) b.1 b.2‖ ≤
          K₁ * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ := fun i₀ =>
      sum_norm_Cmap_deltaB_le σ hh hm hn hrM i₀.1.1 _
    have hG2 := norm_G2bil_le S n hn σ.Vref (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i')) hC
      (hBt _ hs) (hBt _ hs')
    have he : ∀ i₀ : Idx hG S n σ Λ, ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ≤ Real.sqrt N := fun i₀ => by
      have h2 := norm_sq_hsBasis_le hG i₀.2
      have h0 := norm_nonneg ((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)
      calc ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ = Real.sqrt (‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ^ 2) :=
            (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h2
    have hprod : (∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i) b.1 b.2‖) *
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i') b.1 b.2‖ ≤ K₁ ^ 2 * N := by
      calc _ ≤ (K₁ * Real.sqrt N) * (K₁ * Real.sqrt N) :=
            mul_le_mul ((hl1 i).trans (mul_le_mul_of_nonneg_left (he i) hK₁0))
              ((hl1 i').trans (mul_le_mul_of_nonneg_left (he i') hK₁0))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = K₁ ^ 2 * N := by
            rw [show (K₁ * Real.sqrt N) * (K₁ * Real.sqrt N) = K₁ ^ 2 * (Real.sqrt N * Real.sqrt N) by ring,
              Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hexp : 1 ≤ Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ) ≤ ((6 * (3 * hS S + 1) : ℕ) : ℝ) := by
        exact_mod_cast not_lt.1 hfar
      nlinarith
    calc _ ≤ _ := hG2
      _ ≤ Fintype.card (Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = Fintype.card (Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * 1 := (mul_one _).symm
      _ ≤ Fintype.card (Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * (Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
            Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-- **(E2), `𝐆^{(2)}` on the fields of the coordinates**: if `‖B̃_V(y, x)B‖ ≤ C‖1_{B(y)}B‖` for the forms vanishing off
`𝖻(𝒪)` (`Btil_bound_step` at the background), then with `K₁ = 1 + 16L³/r₀` and any `θ ≥ 0`,
`|𝐆^{(2)}(Cδ_{b_i}e_{a_i}, Cδ_{b_j}e_{a_j})| ≤ |Pts|C²K₁²N·e^{6(3h+1)θ}e^{−θ|b_i − b_j|_∞}`; with `b' = 𝖻(𝒪)` the fields
vanish off `𝖻(𝒪)` (`Cmap_zero_off`). -/
theorem G2bil_fld_bound (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n) {C : ℝ} (hC : 0 ≤ C)
    (hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        C * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖G2bil S n σ.Vref (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i'))‖ ≤
      Fintype.card (Pts (hS S)) * C ^ 2 * ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) *
        Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) :=
  G2bil_fld_bound_of_supp hG S n hn hh hm hrM σ hC hBt Λ i i'
    (fun ν z h' => Cmap_zero_off σ _ fun hb => h' ((hbs _).1 hb))
    (fun ν z h' => Cmap_zero_off σ _ fun hb => h' ((hbs _).1 hb)) hθ

end Fields

end RetainedUnit
end CoreLean

end
