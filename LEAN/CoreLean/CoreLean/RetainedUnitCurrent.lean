module

public import CoreLean.RetainedUnitPoincare

@[expose] public section

/-! # `thm:unit-lattice`(i), step 6: the term of the current, the sum over the layer bonds and the blocks

For a linear map `H` from the functions on the layer bonds to the `1`-forms whose columns decay as
`‖(Hδ_pZ)(x)‖ ≤ Be^{-δd(y, y_p)}‖Z‖` for `x ∈ Δ(y)` (the minimiser kernel bound `eq:minimiser-kernel`, `y_p` the
block of the first end of `p`), and a current with `a(x)³‖J(x)‖ ≤ ε`, the pairing is bounded by
`|⟨Hν, J⟩| ≤ 4Bεc Σ_p a(y_p)‖ν(p)‖`, where `c` bounds the weighted summation
`Σ_y e^{-δd(y, q)}a(y) ≤ c a(q)`. The volume of a block, `(a(y)/a₀)⁴` sites, turns the weight `a₀⁴a(y)^{-3}`
of the current into `a(y)`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N]

open Lattices SequenceAverages SequenceIndex ConcretePairing MultiscaleAverages RetainedGauge

local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

lemma norm_ntr_le_mul (X Y : Matrix (Fin N) (Fin N) ℂ) : ‖ntr (X * Y)‖ ≤ ‖X‖ * ‖Y‖ :=
  (norm_ntr_mul_le X Y).trans (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
    (hs_nonneg _) (norm_nonneg _))

lemma card_blockC (S : SeqDom) (y : WalkLocal.Bp S) :
    ((blockC S y).card : ℝ) = WalkLocal.aB S y ^ 4 := by
  rw [SFBounds.card_Blk S y.2, WalkLocal.aB, ← pow_mul, Nat.mul_comm]

/-- The pairing of one column with the current. -/
theorem column_current_le (S : SeqDom) (W J : Forms[S]) (q : WalkLocal.Bp S) {B δ ε m : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hW : ∀ (y : WalkLocal.Bp S) x, x ∈ blockC S y → ∀ i,
      ‖W i x‖ ≤ B * Real.exp (-(δ * WalkLocal.dB S y q)) * m)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ ε)
    {c : ℝ} (hsum : ∑ y : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y ≤
      c * WalkLocal.aB S q) :
    ‖pairForm1 (PairConcrete.aC S) W J‖ ≤ 4 * B * ε * c * (a0 S * WalkLocal.aB S q) * m := by
  have ha := a0_pos S
  rw [pairForm1_aC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha.le _)]
  -- the pointwise bound of a term
  have hpt (y : WalkLocal.Bp S) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ blockC S y) (i : Fin 4) :
      ‖ntr (W i x * J i x)‖ ≤ B * Real.exp (-(δ * WalkLocal.dB S y q)) * m * (ε * (a0 S * WalkLocal.aB S y)⁻¹ ^ 3) := by
    have hv := vectorBlockSpacing_of_mem S y hx
    have hvp : 0 < a0 S * WalkLocal.aB S y := hv ▸ WalkLocal.vectorBlockSpacing_pos S x
    have hJx : ‖J i x‖ ≤ ε * (a0 S * WalkLocal.aB S y)⁻¹ ^ 3 := by
      have := hJ i x
      rw [hv] at this
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hvp 3)]
      linarith
    exact (norm_ntr_le_mul _ _).trans (mul_le_mul (hW y x hx i) hJx (norm_nonneg _) (by positivity))
  have hsplit := UnitSchur.sum_cells (blockC S) (blockC_partition S) (fun x => ∑ i, ntr (W i x * J i x))
  rw [hsplit]
  have hblock (y : WalkLocal.Bp S) : ‖∑ x ∈ blockC S y, ∑ i, ntr (W i x * J i x)‖ ≤
      4 * B * ε * m * Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y / a0 S ^ 3 := by
    have hvp : 0 < a0 S * WalkLocal.aB S y := mul_pos ha (pow_pos (by exact_mod_cast S.Lpos) _)
    have haB : 0 < WalkLocal.aB S y := pow_pos (by exact_mod_cast S.Lpos) _
    calc ‖∑ x ∈ blockC S y, ∑ i, ntr (W i x * J i x)‖
        ≤ ∑ x ∈ blockC S y, ∑ i : Fin 4,
            B * Real.exp (-(δ * WalkLocal.dB S y q)) * m * (ε * (a0 S * WalkLocal.aB S y)⁻¹ ^ 3) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hpt y x hx i))
      _ = (blockC S y).card * (4 * (B * Real.exp (-(δ * WalkLocal.dB S y q)) * m *
            (ε * (a0 S * WalkLocal.aB S y)⁻¹ ^ 3))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ = _ := by
          rw [card_blockC]
          field_simp
  calc a0 S ^ 4 * ‖∑ y, ∑ x ∈ blockC S y, ∑ i, ntr (W i x * J i x)‖
      ≤ a0 S ^ 4 * ∑ y, 4 * B * ε * m * Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y / a0 S ^ 3 :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hblock y))
          (pow_nonneg ha.le _)
    _ = 4 * B * ε * m * a0 S * ∑ y, Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
    _ ≤ 4 * B * ε * m * a0 S * (c * WalkLocal.aB S q) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **`eq:summation` over the blocks**, at the rate `δ`: `Σ_z e^{-δd(y,z)} ≤ c₁(½, 2δ)`. -/
lemma block_summation (S : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.toContSeq.r1 (1 / 2) (2 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : WalkLocal.Bp S) :
    ∑ z : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y z)) ≤ S.toContSeq.c1 (1 / 2) (2 * δ) := by
  have hsum := S.summation_fine (α := 1 / 2) (δ := 2 * δ) (by norm_num) (by positivity) hRM y.2
  rw [show (1 / 2 : ℝ) * (2 * δ) = δ by ring] at hsum
  change (∑ z : WalkLocal.Bp S, Real.exp (-(δ * S.dF y.1 z.1))) ≤ _
  rw [Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq) (fun z => Real.exp (-(δ * S.dF y.1 z)))]
  exact hsum

/-- **The summation weighted by the spacing**: for `δ' = δ - log L/(RM) > 0`,
`Σ_y e^{-δd(y,q)}a(y) ≤ Lc₁(½, 2δ')a(q)` (`lem:distance`(ii) in the form of `pow_sc_le_dF`). -/
lemma block_summation_weighted (S : SeqDom) {δ : ℝ}
    (hδ : 0 < δ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : S.toContSeq.r1 (1 / 2) (2 * (δ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (q : WalkLocal.Bp S) :
    ∑ y : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y ≤
      (S.L * S.toContSeq.c1 (1 / 2) (2 * (δ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))) *
        WalkLocal.aB S q := by
  set κ := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hκ
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hterm (y : WalkLocal.Bp S) : Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y ≤
      S.L * WalkLocal.aB S q * Real.exp (-((δ - κ) * WalkLocal.dB S q y)) := by
    have h1 := (WalkLocal.pow_sc_le_dF S q.1 y.1).1
    have hd : WalkLocal.dB S y q = WalkLocal.dB S q y := S.dF_comm _ _
    rw [hd]
    change Real.exp (-(δ * S.dF q.1 y.1)) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤
      S.L * (S.L : ℝ) ^ (S.toDomSeq).sc q.1 * Real.exp (-((δ - κ) * S.dF q.1 y.1))
    calc Real.exp (-(δ * S.dF q.1 y.1)) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1
        ≤ Real.exp (-(δ * S.dF q.1 y.1)) * (S.L * (S.L : ℝ) ^ (S.toDomSeq).sc q.1 *
            Real.exp (κ * S.dF q.1 y.1)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = S.L * (S.L : ℝ) ^ (S.toDomSeq).sc q.1 * (Real.exp (-(δ * S.dF q.1 y.1)) * Real.exp (κ * S.dF q.1 y.1)) := by
          ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc ∑ y : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y
      ≤ ∑ y : WalkLocal.Bp S, S.L * WalkLocal.aB S q * Real.exp (-((δ - κ) * WalkLocal.dB S q y)) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = S.L * WalkLocal.aB S q * ∑ y : WalkLocal.Bp S, Real.exp (-((δ - κ) * WalkLocal.dB S q y)) := by
        rw [Finset.mul_sum]
    _ ≤ S.L * WalkLocal.aB S q * S.toContSeq.c1 (1 / 2) (2 * (δ - κ)) :=
        mul_le_mul_of_nonneg_left (block_summation S hδ hRM q)
          (mul_nonneg hL0 (pow_nonneg hL0 _))
    _ = _ := by ring

open Classical in
/-- **The term of the current**: `|⟨Hν, J⟩| ≤ 4Bεc Σ_p a(y_p)‖ν(p)‖`. -/
theorem current_term_le (S : SeqDom) (H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Forms[S])
    (J : Forms[S]) (ν : LBond S → Matrix (Fin N) (Fin N) ℂ) (cen : LBond S → WalkLocal.Bp S)
    {B δ ε c : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hker : ∀ p : LBond S, ∀ (y : WalkLocal.Bp S) x, x ∈ blockC S y → ∀ i,
      ‖H (Pi.single p (ν p)) i x‖ ≤ B * Real.exp (-(δ * WalkLocal.dB S y (cen p))) * ‖ν p‖)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp S, ∑ y : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y q)) * WalkLocal.aB S y ≤
      c * WalkLocal.aB S q) :
    ‖pairForm1 (PairConcrete.aC S) (H ν) J‖ ≤
      4 * B * ε * c * ∑ p, a0 S * WalkLocal.aB S (cen p) * ‖ν p‖ := by
  classical
  have hν : ν = ∑ p, Pi.single p (ν p) := (Finset.univ_sum_single ν).symm
  rw [hν, map_sum, map_sum, LinearMap.sum_apply]
  simp only [← hν]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := column_current_le S (H (Pi.single p (ν p))) J (cen p) hB hε (norm_nonneg _) (hker p) hJ (hsum (cen p))
  exact h.trans_eq (by ring)

open Classical in
/-- **The columns of a minimiser** from `eq:minimiser-kernel` (`RetainedLandauMinimiserKernelBounds`): for a retained
layer bond `p` and `Z ∈ 𝔤^c`, `‖(Hδ_pZ)(x)‖ ≤ Be^{-(δ/2)d(y, y_p)}‖Z‖` for `x ∈ Δ(y)`. -/
theorem minimiser_column_le {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S)) (H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Forms[S])
    {δ B : ℝ} {Bβ : ℝ → ℝ} (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (G := G) ΩD U V H δ B Bβ)
    (p : BlockFormDirichlet.retainedLayerBonds S ΩD) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ G.lieC)
    (y : WalkLocal.Bp S) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ blockC S y) (i : Fin 4) :
    ‖H (Pi.single p.val Z) i x‖ ≤
      B * Real.exp (-(δ / 2 * WalkLocal.dB S y (WalkLocal.layerInitialCenter p.val))) * ‖Z‖ := by
  have hac : 0 < p.val.ac := p.val.ac_pos
  set Z' : Matrix (Fin N) (Fin N) ℂ := ((p.val.ac ^ 4 : ℝ) : ℂ) • Z with hZ'
  have hZ'm : Z' ∈ G.lieC := by
    rw [hZ', ← GaugeGroup.mem_lieCSubmodule hG]
    exact Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 hZ)
  have h := (hK y p Z' hZ'm).1 x hx i i false
  have e : ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z') = Z := by
    rw [hZ', smul_smul, inv_mul_cancel₀ (by exact_mod_cast (pow_pos hac 4).ne'), one_smul]
  simp only [e] at h
  have hn : ‖Z'‖ = p.val.ac ^ 4 * ‖Z‖ := by
    rw [hZ', norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hac.le _)]
  have hspace : 0 ≤ (a0 S * WalkLocal.aB S y) *
      ‖WalkLocal.vectorSignedDiff false (PairConcrete.aC S) V i (H (Pi.single p.val Z)) i x‖ :=
    mul_nonneg (mul_nonneg (a0_pos S).le (pow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)
  calc ‖H (Pi.single p.val Z) i x‖
      ≤ B * p.val.ac⁻¹ ^ 4 * Real.exp (-(δ / 2 * WalkLocal.dB S y (WalkLocal.layerInitialCenter p.val))) * ‖Z'‖ :=
        (le_add_of_nonneg_right hspace).trans h
    _ = _ := by
        rw [hn]
        field_simp

/-! ### The data of the term of the current -/

/-- The scales of the old sequence of the step `n` are at most `n`. -/
lemma sc_oldSeq_le_n (S : SeqDom) (n : ℕ) (x : Site (SequenceAverages.N0 S)) :
    (oldSeq S n).toDomSeq.sc x ≤ n := by
  classical
  by_contra h
  have hm := (oldSeq S n).toDomSeq.mem_sc x
  change (oldSeq S n).ef x ∈ (if (oldSeq S n).toDomSeq.sc x ≤ n then S.Ω _ else ∅) at hm
  rw [if_neg h] at hm
  exact Set.notMem_empty _ hm

/-- The block of the first end of a layer bond of the scale `n` of the old sequence has the spacing at most
`a_n`. -/
lemma spacing_cen_le (S : SeqDom) (n : ℕ) (c : LBond (oldSeq S n)) (hc : c.scale = n) :
    a0 (oldSeq S n) * WalkLocal.aB (oldSeq S n) (WalkLocal.layerInitialCenter c) ≤ c.ac := by
  rw [CoreLean.WalkLocal.bondSpacing_eq, hc, WalkLocal.aB]
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (sc_oldSeq_le_n S n _)) (a0_pos _).le

open Classical in
/-- `Σ_c a_c‖(embB B)(c)‖ ≤ Σ_b ‖B(b)‖`, the map from the bonds of `𝖻(𝒪)` to the layer bonds being injective. -/
lemma sum_embB_le (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    ∑ c : LBond (oldSeq S n), c.ac * ‖embB S n B c‖ ≤ ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ := by
  set P : LBond (oldSeq S n) → Prop := fun c =>
    ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 with hP
  have hterm (c : LBond (oldSeq S n)) : c.ac * ‖embB S n B c‖ =
      if h : P c then ‖B h.choose.1 h.choose.2‖ else 0 := by
    unfold embB
    by_cases h : P c
    · rw [dif_pos h, dif_pos h, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le,
        ← mul_assoc, mul_inv_cancel₀ c.ac_pos.ne', one_mul]
    · rw [dif_neg h, dif_neg h, norm_zero, mul_zero]
  simp only [hterm]
  set φ : LBond (oldSeq S n) → Fin 4 × Site (nn (hS S) S.mT S.k n) :=
    fun c => if h : P c then h.choose else (0, 0) with hφ
  have hinj : Set.InjOn φ {c | P c} := by
    intro c hc c' hc' he
    simp only [Set.mem_setOf_eq] at hc hc'
    simp only [hφ, dif_pos hc, dif_pos hc'] at he
    apply Subtype.ext
    rw [← hc.choose_spec.2, ← hc'.choose_spec.2, he]
  calc ∑ c : LBond (oldSeq S n), (if h : P c then ‖B h.choose.1 h.choose.2‖ else 0)
      = ∑ c ∈ Finset.univ.filter P, ‖B (φ c).1 (φ c).2‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : P c
        · rw [dif_pos h, if_pos h]
          simp only [hφ, dif_pos h]
        · rw [dif_neg h, if_neg h]
    _ = ∑ b ∈ (Finset.univ.filter P).image φ, ‖B b.1 b.2‖ := by
        rw [Finset.sum_image]
        intro c hc c' hc' he
        exact hinj (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2 he
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

open Classical in
/-- `Σ_b ‖(hD)(b)‖ ≤ Σ_{c ∈ 𝖼'} ‖(Lq_c)⁻¹D(c)‖`. -/
lemma sum_hmap_le {h m k j : ℕ} {G : GaugeGroup N} {r₀ : ℝ} (σ : CoordSetting G r₀ h m k j)
    (D : Fin 4 × CoarseL h m k j → Matrix (Fin N) (Fin N) ℂ) :
    ∑ b : Fin 4 × Site (nn h m k j), ‖σ.hmap D b.1 b.2‖ ≤ ∑ c ∈ σ.cset, ‖σ.qinv c (D c)‖ := by
  have hb (b : Fin 4 × Site (nn h m k j)) :
      ‖σ.hmap D b.1 b.2‖ ≤ ∑ c ∈ σ.cset, ‖deltaB (cb h m k j c) (σ.qinv c (D c)) b.1 b.2‖ := by
    unfold CoordSetting.hmap
    rw [Finset.sum_apply, Finset.sum_apply]
    exact norm_sum_le _ _
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => le_of_eq ?_
  rw [Finset.sum_eq_single (cb h m k j c)]
  · simp [deltaB]
  · intro b _ hb'
    by_cases h1 : b.1 = (cb h m k j c).1
    · have h2 : b.2 ≠ (cb h m k j c).2 := fun h2 => hb' (Prod.ext h1 h2)
      simp [deltaB, h1, h2]
    · simp [deltaB, h1]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ### The boxes `B¹(c)` cover each bond at most eight times -/

lemma exists_offP {h : ℕ} {v : Fin 4 → ℤ} (hv : AxialReference.InM h v) : ∃ x : BlockPaths.Pts h, BlockPaths.offP h x = v := by
  refine ⟨fun σ => ⟨(v σ + h).toNat, by have := hv σ; omega⟩, funext fun σ => ?_⟩
  have := hv σ
  simp only [BlockPaths.offP]
  omega

/-- A site of `B¹(c)` lies in the block of `c₋` or in that of `c₊`. -/
lemma inBc_cases {h m k j : ℕ} (hj : j < k) (w : Site (nn h m k (j + 1))) (μ : Fin 4) (z : Site (nn h m k j))
    (hz : InBc (up h m k j w) h μ z) :
    ∃ x : BlockPaths.Pts h, z = LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x) ∨
      z = LatticePaths.ofs (up h m k j (w + unit _ μ)) (BlockPaths.offP h x) := by
  set v := AxialReference.rep (up h m k j w) h z with hv
  have hz' : z = LatticePaths.ofs (up h m k j w) v := (CoreLean.StraightExtension.ofs_rep _ h z).symm
  rcases hz with hm | hp
  · obtain ⟨x, hx⟩ := exists_offP hm
    exact ⟨x, Or.inl (hx ▸ hz')⟩
  · set v' : Fin 4 → ℤ := v - Pi.single μ ((2 * h + 1 : ℕ) : ℤ) with hv'
    have hin : AxialReference.InM h v' := by
      intro σ
      have := hp σ
      by_cases hσ : σ = μ
      · rw [hσ]
        have hμ := (hp μ).2 rfl
        have e : v μ = AxialReference.rep (up h m k j w) h z μ := rfl
        simp only [hv', Pi.sub_apply, Pi.single_eq_same]; push_cast; omega
      · simp only [hv', Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero]; exact this.1 hσ
    obtain ⟨x, hx⟩ := exists_offP hin
    refine ⟨x, Or.inr ?_⟩
    rw [hx, LevelsBridge.up_add h m k j hj, up_unit, hz']
    have e : v = v' + Pi.single μ ((2 * h + 1 : ℕ) : ℤ) := by rw [hv']; abel
    rw [e, LatticePaths.ofs_add_single]
    funext σ
    simp only [LatticePaths.ofs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

lemma ofs_offP_injective {h m k j : ℕ} (hj : j < k) (w : Site (nn h m k (j + 1))) :
    Function.Injective fun x : BlockPaths.Pts h => LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x) := by
  intro x x' e
  have := (blockDec_bijective h m k j hj).1 (a₁ := (w, x)) (a₂ := (w, x')) e
  exact (Prod.ext_iff.1 this).2

open Classical in
/-- The sum over `B¹(c)` by the two blocks. -/
lemma sum_inBc_le {h m k j : ℕ} (hj : j < k) (w : Site (nn h m k (j + 1))) (μ : Fin 4)
    (F : Site (nn h m k j) → ℝ) (hF : ∀ z, 0 ≤ F z) :
    ∑ z, (if InBc (up h m k j w) h μ z then F z else 0) ≤
      ∑ x : BlockPaths.Pts h, F (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x)) +
        ∑ x : BlockPaths.Pts h, F (LatticePaths.ofs (up h m k j (w + unit _ μ)) (BlockPaths.offP h x)) := by
  set I₁ := Finset.univ.image fun x : BlockPaths.Pts h => LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x)
  set I₂ := Finset.univ.image fun x : BlockPaths.Pts h =>
    LatticePaths.ofs (up h m k j (w + unit _ μ)) (BlockPaths.offP h x)
  have e1 : ∑ x : BlockPaths.Pts h, F (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x)) = ∑ z ∈ I₁, F z := by
    rw [Finset.sum_image fun x _ x' _ e => ofs_offP_injective hj w e]
  have e2 : ∑ x : BlockPaths.Pts h, F (LatticePaths.ofs (up h m k j (w + unit _ μ)) (BlockPaths.offP h x)) =
      ∑ z ∈ I₂, F z := by
    rw [Finset.sum_image fun x _ x' _ e => ofs_offP_injective hj (w + unit _ μ) e]
  have hI (I : Finset (Site (nn h m k j))) : ∑ z ∈ I, F z = ∑ z, if z ∈ I then F z else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, e2, hI I₁, hI I₂, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : InBc (up h m k j w) h μ z
  · rw [if_pos hz]
    obtain ⟨x, hx | hx⟩ := inBc_cases hj w μ z hz
    · have : z ∈ I₁ := Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx.symm⟩
      rw [if_pos this]
      have := hF z
      split_ifs <;> linarith
    · have : z ∈ I₂ := Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx.symm⟩
      rw [if_pos this]
      have := hF z
      split_ifs <;> linarith
  · rw [if_neg hz]
    have := hF z
    split_ifs <;> linarith

open Classical in
/-- `‖restrictC B‖² ≤ Σ_ν Σ_{z ∈ B¹(c)} ‖B_ν(z)‖²`. -/
lemma normC_sq_le {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) (B : Form1 N n) :
    normC y h μ B ^ 2 ≤ ∑ ν, ∑ z, (if InBc y h μ z then ‖B ν z‖ ^ 2 else 0) := by
  classical
  set T := ∑ ν, ∑ z, (if InBc y h μ z then ‖B ν z‖ ^ 2 else 0) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hpt (ν : Fin 4) (z : Site n) : ‖restrictC y h μ B ν z‖ ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    unfold restrictC
    split_ifs with hb
    · have h1 : ‖B ν z‖ ^ 2 ≤ ∑ z', (if InBc y h μ z' then ‖B ν z'‖ ^ 2 else 0) := by
        have := Finset.single_le_sum (f := fun z' => if InBc y h μ z' then ‖B ν z'‖ ^ 2 else 0)
          (fun z' _ => by split_ifs <;> positivity) (Finset.mem_univ z)
        simpa only [if_pos hb.1] using this
      exact h1.trans (Finset.single_le_sum (f := fun ν' => ∑ z', (if InBc y h μ z' then ‖B ν' z'‖ ^ 2 else 0))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ ν))
    · rw [norm_zero, sq, mul_zero]; exact hT0
  have hn : normC y h μ B ≤ Real.sqrt T := by
    unfold normC
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun ν => ?_
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun z => hpt ν z
  have h0 : 0 ≤ normC y h μ B := norm_nonneg _
  calc normC y h μ B ^ 2 ≤ Real.sqrt T ^ 2 := pow_le_pow_left₀ h0 hn 2
    _ = T := Real.sq_sqrt hT0

/-- **The boxes cover each bond at most eight times**: `Σ_{c ∈ 𝖼'} ‖B‖_c² ≤ 8Σ_b ‖B(b)‖²`. -/
theorem sum_normC_sq_le {h m k j : ℕ} {G : GaugeGroup N} {r₀ : ℝ} (σ : CoordSetting G r₀ h m k j) (hj : j < k)
    (B : Form1 N (nn h m k j)) :
    ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 B ^ 2 ≤ 8 * ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
  classical
  set Gw : Site (nn h m k (j + 1)) → ℝ := fun w =>
    ∑ ν, ∑ x : BlockPaths.Pts h, ‖B ν (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x))‖ ^ 2 with hGw
  have hGw0 (w : Site (nn h m k (j + 1))) : 0 ≤ Gw w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hc (c : Fin 4 × CoarseL h m k j) : normC (cm h m k j c) h c.1 B ^ 2 ≤ Gw c.2 + Gw (c.2 + unit _ c.1) := by
    refine (normC_sq_le _ h c.1 B).trans ?_
    calc ∑ ν, ∑ z, (if InBc (cm h m k j c) h c.1 z then ‖B ν z‖ ^ 2 else 0)
        ≤ ∑ ν, (∑ x : BlockPaths.Pts h, ‖B ν (LatticePaths.ofs (up h m k j c.2) (BlockPaths.offP h x))‖ ^ 2 +
            ∑ x : BlockPaths.Pts h,
              ‖B ν (LatticePaths.ofs (up h m k j (c.2 + unit _ c.1)) (BlockPaths.offP h x))‖ ^ 2) :=
          Finset.sum_le_sum fun ν _ => sum_inBc_le hj c.2 c.1 (fun z => ‖B ν z‖ ^ 2) fun _ => by positivity
      _ = _ := by rw [Finset.sum_add_distrib]
  have hall : ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 B ^ 2 ≤
      ∑ c : Fin 4 × CoarseL h m k j, (Gw c.2 + Gw (c.2 + unit _ c.1)) :=
    (Finset.sum_le_sum fun c _ => hc c).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ => add_nonneg (hGw0 _) (hGw0 _))
  have hshift (μ : Fin 4) : ∑ w : Site (nn h m k (j + 1)), Gw (w + unit _ μ) = ∑ w, Gw w :=
    Fintype.sum_equiv (Equiv.addRight (unit _ μ)) _ _ fun _ => rfl
  have htot : ∑ w : Site (nn h m k (j + 1)), Gw w = ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [hGw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Fintype.sum_prod_type' (fun w x => ‖B ν (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x))‖ ^ 2)]
    exact (blockDec_bijective h m k j hj).sum_comp (fun z => ‖B ν z‖ ^ 2)
  refine hall.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, hshift, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- `Σ_{c ∈ 𝖼'} ‖(Lq_c)⁻¹C̃^{(2)}(B)(c)‖ ≤ (16L³/r₀²)·8Σ_b ‖B(b)‖²`, by `lem:unit-average-bond`(ii)
(`Ct2_bound`), `prop:unit-linearising` (`coord_linearising_i`), and the count of the boxes. -/
theorem sum_qinv_Ct2_le {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) (B : Form1 N (nn h m k j)) :
    ∑ c ∈ σ.cset, ‖σ.qinv c (σ.Ct2 B c)‖ ≤
      16 * Lr h ^ 3 / r0 h rM ^ 2 * (8 * ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2) := by
  have hr := r0_pos (h := h) hrM
  have hc (c : Fin 4 × CoarseL h m k j) (hc : c ∈ σ.cset) :
      ‖σ.qinv c (σ.Ct2 B c)‖ ≤ 16 * Lr h ^ 3 / r0 h rM ^ 2 * normC (cm h m k j c) h c.1 B ^ 2 := by
    have hq := (coord_linearising_i σ hh hm hj hrM hc).2.2.2.1
    have h2 := Ct2_bound (coordBondHyp σ hh hm hj hc) hrM B
    calc ‖σ.qinv c (σ.Ct2 B c)‖ ≤ ‖σ.qinv c‖ * ‖σ.Ct2 B c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * Lr h ^ 3) * (8 * normC (cm h m k j c) h c.1 B ^ 2 / r0 h rM ^ 2) :=
          mul_le_mul hq h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc ∑ c ∈ σ.cset, ‖σ.qinv c (σ.Ct2 B c)‖
      ≤ ∑ c ∈ σ.cset, 16 * Lr h ^ 3 / r0 h rM ^ 2 * normC (cm h m k j c) h c.1 B ^ 2 :=
        Finset.sum_le_sum fun c hc' => hc c hc'
    _ = 16 * Lr h ^ 3 / r0 h rM ^ 2 * ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 B ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_normC_sq_le σ hj B) (by positivity)

open Classical in
/-- A minimiser does not see the data off the retained layer bonds. -/
lemma dirichletH1_single_of_not_retained {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms[S]) (V : Config N (SequenceAverages.N0 S)) (p : LBond S)
    (hp : p ∉ BlockFormDirichlet.retainedLayerBonds S ΩD) (Z : Matrix (Fin N) (Fin N) ℂ) :
    WalkLocal.dirichletH1 hG ΩD V J (Pi.single p Z) = 0 := by
  have h0 : WalkLocal.retainedLayerInverseL hG ΩD V (WalkLocal.dirichletG1 hG ΩD V J) (Pi.single p Z) = 0 := by
    funext c
    rw [WalkLocal.retainedLayerInverseL_apply]
    have e : (fun q : BlockFormDirichlet.retainedLayerBonds S ΩD => (Pi.single p Z : LBond S → _) q.val) = 0 := by
      funext q
      have hq : q.val ≠ p := fun h' => hp (h' ▸ q.2)
      simp [Pi.single_apply, hq]
    rw [e, map_zero]
    simp [BlockFormDirichlet.extendLayerData]
  rw [WalkLocal.dirichletH1]
  simp only [LinearMap.comp_apply, h0, map_zero]

open Classical in
lemma embB_scale (S : SeqDom) (n : ℕ) (F : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hc : embB S n F c ≠ 0) : c.scale = n := by
  unfold embB at hc
  split_ifs at hc with h
  · obtain ⟨b, _, hb⟩ := h
    unfold LBond.scale
    rw [← hb]
  · exact absurd rfl hc

open Classical in
/-- **Step 6 of `thm:unit-lattice`(i), the term of the current**:
`|⟨H₁ a_n^{-1}hC̃^{(2)}(B), J⟩| ≤ 4B₀εc·(16L³/r₀²)·8Σ_b ‖B(b)‖²`. The minimiser enters through the bounds of its columns, and
the current through its bounds at the bonds of the Dirichlet domain, off which the minimiser vanishes. -/
theorem unit_current_le_of_columns {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) (hn : n < S.k)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Forms[oldSeq S n]) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n))
    {δ B₀ ε c : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hcol : ∀ (p : BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD) (Z : Matrix (Fin N) (Fin N) ℂ), Z ∈ G.lieC →
      ∀ (y : WalkLocal.Bp (oldSeq S n)) (x : Site (SequenceAverages.N0 (oldSeq S n))), x ∈ blockC (oldSeq S n) y → ∀ i,
      ‖WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J (Pi.single p.val Z) i x‖ ≤
        B₀ * Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y (WalkLocal.layerInitialCenter p.val))) * ‖Z‖)
    (hν : ∀ p, embB S n (σ.hmap fun c => σ.Ct2 B c) p ∈ G.lieC)
    (hJ : ∀ i x, x ∈ SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i → WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q) :
    ‖pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J (embB S n (σ.hmap fun c => σ.Ct2 B c))) J‖ ≤
      4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 *
        (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2)) := by
  set H := WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J with hH
  set ν := embB S n (σ.hmap fun c => σ.Ct2 B c) with hνdef
  have hker : ∀ p : LBond (oldSeq S n), ∀ (y : WalkLocal.Bp (oldSeq S n)) x, x ∈ blockC (oldSeq S n) y → ∀ i,
      ‖H (Pi.single p (ν p)) i x‖ ≤
        B₀ * Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y (WalkLocal.layerInitialCenter p))) * ‖ν p‖ := by
    intro p y x hx i
    by_cases hp : p ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD
    · exact hcol ⟨p, hp⟩ _ (hν p) y x hx i
    · rw [hH, dirichletH1_single_of_not_retained hG (oldSeq S n) ΩD J V p hp]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  -- the current cut off to the bonds of the Dirichlet domain
  obtain ⟨J', hJ'd⟩ : ∃ J' : Forms[oldSeq S n], J' = fun i x => if x ∈ SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i then J i x else 0 :=
    ⟨_, rfl⟩
  have hH0 : ∀ i x, x ∉ SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i → H ν i x = 0 := fun i x hx => by
    have e : SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) (H ν) = H ν :=
      CompressedInverse.P_cinv (SequenceOperators.piF1_idem hG ((oldSeq S n).ef ⁻¹' ΩD)) _
    rw [← e]
    show (SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i).indicator (fun x => CoreLean.piProj hG (H ν i x)) x = 0
    rw [Set.indicator_of_notMem hx]
  have hJe : pairForm1 (PairConcrete.aC (oldSeq S n)) (H ν) J = pairForm1 (PairConcrete.aC (oldSeq S n)) (H ν) J' := by
    rw [pairForm1_apply, pairForm1_apply]
    unfold pair1 pair0
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => congrArg _ ?_
    by_cases hx : x ∈ SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i
    · rw [hJ'd]; simp only [hx, ite_true]
    · rw [hH0 i x hx, zero_mul, zero_mul]
  have hJ' : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J' i x‖ ≤ ε := fun i x => by
    rw [hJ'd]
    by_cases hx : x ∈ SequenceOperators.bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i
    · simp only [hx, ite_true]; exact hJ i x hx
    · simp only [hx, ite_false, norm_zero, mul_zero]; exact hε
  have h1 := current_term_le (oldSeq S n) H J' ν WalkLocal.layerInitialCenter hB₀ hε hker hJ' hsum
  rw [← hJe] at h1
  have h2 : ∑ p, a0 (oldSeq S n) * WalkLocal.aB (oldSeq S n) (WalkLocal.layerInitialCenter p) * ‖ν p‖ ≤
      ∑ p : LBond (oldSeq S n), p.ac * ‖ν p‖ := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : ν p = 0
    · rw [hp, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (spacing_cen_le S n p (embB_scale S n _ p hp)) (norm_nonneg _)
  have h3 := sum_embB_le S n (σ.hmap fun c => σ.Ct2 B c)
  have h4 := sum_hmap_le σ (fun c => σ.Ct2 B c)
  have h5 := sum_qinv_Ct2_le σ hh hm hn hrM B
  have hcoef : 0 ≤ 4 * B₀ * ε * c := by
    have hc0 : 0 ≤ c := by
      obtain ⟨q⟩ : Nonempty (WalkLocal.Bp (oldSeq S n)) :=
        ⟨⟨SmallFieldBlocks.bc (oldSeq S n).toDomSeq 0, SFBounds.bc_mem_detB (oldSeq S n) 0⟩⟩
      have hs := hsum q
      have h0 : 0 ≤ ∑ y : WalkLocal.Bp (oldSeq S n),
          Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y :=
        Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) _)
      have haB : 0 < WalkLocal.aB (oldSeq S n) q := pow_pos (by exact_mod_cast (oldSeq S n).Lpos) _
      exact nonneg_of_mul_nonneg_left (h0.trans hs) haB
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans (h4.trans h5))) hcoef)

open Classical in
/-- The term of the current from the kernel bounds of the minimiser, `eq:minimiser-kernel`, and the bounds of the current. -/
theorem unit_current_le {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) (hn : n < S.k)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U' V : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Forms[oldSeq S n]) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n))
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U' V
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J) δ B₀ Bβ)
    (hν : ∀ p, embB S n (σ.hmap fun c => σ.Ct2 B c) p ∈ G.lieC)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q) :
    ‖pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J (embB S n (σ.hmap fun c => σ.Ct2 B c))) J‖ ≤
      4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 *
        (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2)) :=
  unit_current_le_of_columns hG S n hn ΩD V J σ hh hm hrM B hB₀ hε
    (fun p _ hZ y x hx i => minimiser_column_le hG (oldSeq S n) ΩD U' V _ hK p hZ y x hx i) hν (fun i x _ => hJ i x) hsum

end RetainedUnit
end CoreLean
