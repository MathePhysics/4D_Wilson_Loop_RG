module

public import CoreLean.WilsonLoop.Core.PlainChainPiece
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined

/-!
# The two logarithms of a kept operation

Core, `eq:read-boundary-field`, `eq:kept-rotation` and `lem:kept-pieces`.
On a boundary bond the relative field enters through the average of
a move on the two endpoint blocks. The gauge contributes at both ends.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex PairConcrete RetainedSmallField
  Lattices SeqDom SequenceAverages WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- Local data of the plain configuration on the two blocks read by
a boundary bond. The scale of the move can differ from the reading
scale. -/
def DomainSeq.PlainBoundaryPatch {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (G : GaugeGroup N) (V : Config N S.size)
    (W : Finset (Site S.size)) (p : Site S.size → ℝ) {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) (ρ t : ℝ) : Prop :=
  S.bondCells hi b ⊆ W ∧
  (∀ x ∈ S.bondCells hi b, p x ≤ t ∧ S.spacing i * p x ≤ D.spacingAt x * t) ∧
  (∃ (U : GField G S.size) (A : Form1 N S.size)
      (k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    IsComplexMoveOn G ρ 0 (S.spacing i) (S.bondCells hi b) U A 0 k V) ∧
  let M := S.complexAverage i hi V b.1 b.2
  M ∈ G.complexified ⊔ G.carrier ∧ ‖M.val‖ * ‖(M⁻¹).val‖ ≤ 2

/-- The unrotated row in `eq:read-boundary-field`, with a uniform
chart for all reading scales. -/
theorem exists_plainBoundaryRow (hG : G.LieInput) (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
      {p : Site S.size → ℝ} {V V' : Config N S.size} {H : Form1 N S.size}
      {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    D.IsLayerMove G W V p H w V' →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {t : ℝ},
    0 ≤ t → t ≤ ρ → D.PlainBoundaryPatch G V W p hi b ρ t →
    let B := bondRows (S.complexAverages V' i) (S.complexAverages V i) b
    B ∈ G.lieC ∧ ‖B‖ ≤ K * t ∧
    ‖(S.complexAverages V' i b.1 b.2 * (S.complexAverages V i b.1 b.2)⁻¹).val - 1‖ < 1 := by
  obtain ⟨r, C, hr, hC, havg⟩ := exists_complexAverage_formMove_eq hG L
  obtain ⟨c, hc, hlog⟩ := exists_bondRows_mem_lieC G
  let K := 4 * C + 16
  have hK : 1 ≤ K := by unfold K; linarith only [hC]
  have hK₀ := one_pos.trans_le hK
  let ρ := min r (min (1 / 4) (min (1 / 2) c / K))
  refine ⟨ρ, 2 * K, by unfold ρ; positivity, by linarith only [hK], ?_⟩
  intro S hL hm e R he D W p V V' H w h i hi b t ht htρ hpatch B
  obtain ⟨hW, hsize, ⟨U, A, k, hv⟩, hM, hcond⟩ := hpatch
  have hr' : ρ ≤ r := min_le_left _ _
  obtain ⟨htr, ht₁, ht₂⟩ := (show t ≤ r ∧ t ≤ 1 / 4 ∧ K * t ≤ min (1 / 2) c from by
    obtain ⟨a, hrest⟩ := le_min_iff.mp htρ
    obtain ⟨b, d⟩ := le_min_iff.mp hrest
    exact ⟨a, b, (le_div_iff₀' hK₀).mp d⟩)
  have hF : IsComplexMoveOn G r t (S.spacing i) (S.bondCells hi b) U A H k V := by
    refine ⟨fun q hq ↦ (hv.plaq_le q hq).trans (mul_le_mul_of_nonneg_right hr' (sq_nonneg _)),
      hv.eqOn, fun d hd ↦ ⟨(hv.base_le d hd).1, (hv.base_le d hd).2.trans hr'⟩,
      ?_, hv.gauge_mem, hv.gauge_le⟩
    intro d hd
    have hx := (mem_bondsIn.mp hd).1
    refine ⟨h.mem_lieC _ _, le_of_mul_le_mul_left ?_ (D.spacingAt_pos d.2)⟩
    rw [mul_left_comm]
    have h₁ := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ d.2) d.1)
      (D.spacingAt_pos d.2).le).trans (h.mul_norm_form_le (hW hx))
    exact (mul_le_mul_of_nonneg_left h₁ (S.spacing_pos i).le).trans (hsize _ hx).2
  have hsup : G.complexified ≤ G.complexified ⊔ G.carrier := le_sup_left
  have hw (x) (hx : x ∈ S.bondCells hi b) : ‖(w x).val - 1‖ ≤ t :=
    (h.norm_gauge_sub_one_le (hW hx)).trans (hsize x hx).1
  have hx := hw _ (S.centre_mem_bondCells_left hi b)
  have hy := hw _ (S.centre_mem_bondCells_right hi b)
  obtain ⟨Z, hZ, hn, heq⟩ := havg hL hm ht htr hF
    (W₁ := V') (w := w) (fun d hd ↦ h.eq_gauge_moveC d (bondsIn_mono hW hd))
    (hsup (h.gauge_mem_complexified _)) (fun X ↦ (norm_Ad_le_two_of_near (hx.trans ht₁) X).1)
  let M := S.complexAverage i hi V b.1 b.2
  let Q := S.complexAverage i hi V' b.1 b.2 * M⁻¹
  have hmem : Q ∈ G.complexified ⊔ G.carrier := by
    let T := G.complexified ⊔ G.carrier
    unfold Q
    rw [heq, Config.gauge]
    exact T.mul_mem (T.mul_mem (hsup (expU_mem_complexified hG hZ))
      (T.mul_mem (T.mul_mem (hsup (h.gauge_mem_complexified _)) hM)
        (T.inv_mem (hsup (h.gauge_mem_complexified _))))) (T.inv_mem hM)
  have hq : ‖Q.val - 1‖ ≤ K * t := by
    have hCt : 2 * (C * t) ≤ 1 := by
      have hle := (le_min_iff.mp ht₂).1
      unfold K at hle
      linarith only [hle, ht]
    have h₁ := norm_expU_I_smul_sub_one_le_two_mul (hn.trans (by linarith only [hCt]))
    have h₂ := Units.norm_mul_mul_inv_mul_inv_sub_one_le (by norm_num : (1 : ℝ) ≤ 2)
      hcond hx hy ht₁
    have h₃ := norm_mul_mul_sub_one_le h₁ h₂
      (show ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 by simp)
    rw [mul_one] at h₃
    unfold Q M
    rw [heq, Config.gauge, mul_assoc, Units.val_mul]
    refine h₃.trans ?_
    unfold K
    linarith only [hn, mul_le_mul_of_nonneg_right
      (by linarith only [hn, hCt] : 2 * ‖Z‖ ≤ 1) ht, mul_nonneg hC.le ht]
  unfold B
  rw [S.complexAverages_of_le V' hi, S.complexAverages_of_le V hi]
  have hl := hlog (V := S.complexAverage i hi V') (V₀ := S.complexAverage i hi V)
    (b := b) hmem hq (le_min_iff.mp ht₂).2
  exact ⟨hl.1, hl.2.1.trans_eq (by ring), hq.trans_lt ((le_min_iff.mp ht₂).1.trans_lt
    (by norm_num))⟩

omit [CompactSpace G.carrier] in
private theorem plainRotation_ad {r : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {t : ℝ} (ht : t ≤ 1) (h : AnchorBound r (t / 3)) : AdBound r (1 + t) := by
  have ht₀ : 0 ≤ t := by linarith only [(norm_nonneg _).trans h.1]
  exact h.adBound (by linarith only [mul_le_mul_of_nonneg_right ht ht₀, ht₀])

omit [NeZero N] [CompactSpace G.carrier] in
private theorem plainAge_half {n m i : ℕ} (hm : m < n) (hi : i ≤ m) :
    (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (m - i) / 2 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    (by omega : m - i + 1 ≤ n - i)
  rwa [pow_succ, ← div_eq_mul_inv] at h

/-- The smallness conditions of `lem:kept-pieces` for the actual change
of a piece. The input rotation and boundary field use the order of
the operation. Unused entries of the latter are extended by zero.
The quotient on every boundary bond is in the principal chart. -/
theorem Label.exists_keptPieceChange_isSmall (hG : G.LieInput) (L : ℕ) :
    ∃ r ρ K : ℝ, 0 < r ∧ 0 < ρ ∧ 1 ≤ K ∧
    ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n m : ℕ} {ℓ : Label C n} (hm : m < n),
    ∀ {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
      {W : Finset (Site C.size)} {p : Site C.size → ℝ}
      {U V V' : Config N C.size} {H : Form1 N C.size}
      {k w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {g : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {h : Fin m → Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)}
      {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
      {Z : ℝ} {rb : BoundaryRadii}
      {Ω : ℕ → Finset (Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
      {Y : Finset (Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))},
    D.IsLayerMove G W V p H w V' → 1 ≤ Z → rb.IsValid m →
    (∀ i, 1 ≤ i → i ≤ m → rb.field i ≤ 1 / 64) →
    (∀ x, k x ∈ G.complexified) → (∀ x, ‖(w x).val - 1‖ ≤ r) →
    (∀ x, g x ∈ G.complexified) → IsRotation G Ω ⟨rb.rotation, 1, rb.field⟩ n Y g →
    IsBoundaryField G ⟨rb.rotation, 1/2, rb.field⟩ m Sd h →
    (∀ (i : Fin m) μ x, (μ, x) ∉ Sd (i + 1) → h i μ x = 0) →
    let e := ℓ.toDomainSeq.size_eq_N0
    let u := blockChainTransport ℓ.toDomainSeq.toSeqDom (U.cast e)
    let a := fun x ↦ (u x)⁻¹ * k (x.cast e.symm)
    let d := ℓ.keptPieceChange m U V V' k w g h Sd
    (∀ x, u x ∈ G.complexified) →
    (∀ y ∈ W, ∀ B, ‖Ad (k y)⁻¹ B‖ ≤ 16 * ‖B‖) →
    (∀ x ∈ Y, ∀ i, 1 ≤ i → i ≤ m → (x ∈ Ω i ∨ i = 1) → x ∉ Ω (i + 1) →
      let t := rb.rotation i * 2⁻¹ ^ (m - i)
      x.cast e.symm ∈ W ∧ Z * p (x.cast e.symm) ≤ t / 3072 ∧ AnchorBound (a x) (t / 16 / 3)) →
    (∀ (i : Fin m) μ x, (μ, x) ∈ Sd (i + 1) →
      let y := x.cast e.symm
      let t := (2⁻¹ : ℝ) ^ (m - (i + 1))
      y ∈ W ∧ Z * p y ≤ t / 6144 ∧ AnchorBound (a x) (t / 32 / 3) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ ρ ∧ Z * (K * q) ≤ rb.field (i + 1) * t / 4096 ∧
        D.PlainBoundaryPatch G V W p (i.isLt.le.trans (hm.le.trans ℓ.ord_le))
          (μ, (C.cells i (i.isLt.le.trans (hm.le.trans ℓ.ord_le))).cubeOf y) ρ q) →
    d.IsSmall G Z rb Ω Y Sd ∧
    ∀ (i : Fin m) μ x, (μ, x) ∈ Sd (i + 1) →
      let y := (C.cells i (i.isLt.le.trans (hm.le.trans ℓ.ord_le))).cubeOf (x.cast e.symm)
      ‖(C.complexAverages V' i μ y * (C.complexAverages V i μ y)⁻¹).val - 1‖ < 1 := by
  obtain ⟨r, hr, hr', hlog⟩ := exists_layerRows_one_mem_rowPolydiscC.{0} G
  obtain ⟨ρ, K, hρ, hK, hrow⟩ := exists_plainBoundaryRow hG L
  refine ⟨r, ρ, K, hr, hρ, hK, ?_⟩
  intro C hL hmT n m ℓ hm e₀ R he D W p U V V' H k w g h Sd Z rb Ω Y
    hmove hZ hv hfield hk hw hg hrot hh hoff e u a d hu had hlayer hpatch
  refine ⟨?_, ?_⟩
  swap
  · intro i μ x hx
    obtain ⟨-, -, -, q, hq, hqρ, -, hB⟩ := hpatch i μ x hx
    exact (hrow hL hmT hmove hq hqρ hB).2.2
  have hZ₀ := zero_le_one.trans hZ
  have hmk := hm.le.trans ℓ.ord_le
  have hLmem (x) : d.L x ∈ G.lieC := by
    let y := x.cast e.symm
    have hsup : G.complexified ≤ G.complexified ⊔ G.carrier := le_sup_left
    have h₁ := (hlog (fun _ : Unit ↦ w y) r hr.le le_rfl
      (fun _ ↦ hsup (hmove.gauge_mem_complexified y)) (fun _ ↦ hw y)).1 ()
    rw [layerRows, Pi.one_apply, inv_one, mul_one] at h₁
    exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hk y)) h₁
  have hLsize (x : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)) (hx : x.cast e.symm ∈ W) :
      Z * ‖d.L x‖ ≤ 32 * (Z * p (x.cast e.symm)) := by
    let y := x.cast e.symm
    have h₁ := had y hx ((-Complex.I) • Average.logU (w y))
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Average.logU] at h₁
    have h₂ := RegularAverages.norm_LogM_le ((hw y).trans hr')
    have h₃ := hmove.norm_gauge_sub_one_le hx
    rw [mul_left_comm (32 : ℝ) Z]
    exact mul_le_mul_of_nonneg_left (h₁.trans (by linarith only [h₂, h₃])) hZ₀
  have heq (x) : d.r x = (a x)⁻¹ := by
    simp only [a, mul_inv_rev, inv_inv]
    rfl
  have hbond (i : Fin m) (μ) (x) (hx : (μ, x) ∈ Sd (i + 1)) :
      let t := (2⁻¹ : ℝ) ^ (m - (i + 1))
      d.B i μ x ∈ G.lieC ∧ d.h i μ x ∈ G.lieC ∧ Z * ‖d.L x‖ ≤ t / 192 ∧
      Z * ‖d.B i μ x‖ ≤ rb.field (i + 1) * t / 256 ∧
      AdBound (d.r x) (1 + t / 32) ∧ ‖d.h i μ x‖ ≤ rb.field (i + 1) * (1 + t / 2) / 2 := by
    intro t
    obtain ⟨hy, hp, ha, q, hq, hqρ, hqK, hB⟩ := hpatch i μ x hx
    obtain ⟨hb, hn, -⟩ := hrow hL hmT hmove hq hqρ hB
    have hi := i.isLt.le.trans hmk
    let y := x.cast e.symm
    let B := bondRows (C.complexAverages V' i) (C.complexAverages V i)
      (μ, (C.cells i hi).cubeOf y)
    have hval : d.B i μ x = Ad (k y)⁻¹ B := by
      simp only [d, keptPieceChange, ite_eq_left hx, dite_eq_left hi]
      rfl
    obtain ⟨hl, hnorm⟩ := hh i μ x hx
    rw [hval, heq]
    refine ⟨GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hk y)) hb, hl,
      (hLsize x hy).trans ?_, ?_, plainRotation_ad ?_ ha.inv, hnorm.le.trans_eq ?_⟩
    · exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring)
    · have h₁ := (had y hy B).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
      change Z * (K * q) ≤ rb.field (i + 1) * t / 4096 at hqK
      exact (mul_le_mul_of_nonneg_left h₁ hZ₀).trans (by linarith only [hqK])
    · have ht : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [ht]
    · change rb.field _ * (1 + 1 / 2 * t) / 2 = _
      ring
  refine ⟨hv, hLmem, fun x ↦ G.complexified.mul_mem (G.complexified.inv_mem (hk _)) (hu x),
    hg, ?_, ?_, hbond⟩
  · intro i μ x
    by_cases hx : (μ, x) ∈ Sd (i + 1)
    swap
    · simp only [d, keptPieceChange, ite_eq_right hx, hoff i μ x hx]
      simp [Ad]
    obtain ⟨-, -, -, hb, ha, hn⟩ := hbond i μ x hx
    let t := (2⁻¹ : ℝ) ^ (m - (i + 1))
    have ht : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht₀ : 0 ≤ t := by unfold t; positivity
    have h₁ := hfield (i + 1) (by omega) i.isLt
    have h₂ := mul_le_mul h₁ ht ht₀ (by norm_num)
    unfold t at h₂
    have h₃ := (ha (d.h i μ x)).1
    refine ⟨hb.trans (by linarith only [h₂]), h₃.trans ?_⟩
    have h₄ : ‖d.h i μ x‖ ≤ 1 / 64 := by linarith only [hn, h₁, h₂]
    exact (mul_le_mul (by linarith only [ht] : 1 + t / 32 ≤ 2) h₄
      (norm_nonneg _) zero_le_two).trans (by norm_num)
  · intro x hx i hi hi' hx₁ hx₂ t
    obtain ⟨hy, hp, ha⟩ := hlayer x hx i hi hi' hx₁ hx₂
    have hθ := hv.rotation_mem i hi hi'
    have ht : t ≤ 1 := (mul_le_of_le_one_right hθ.1.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hθ.2
    rw [heq]
    refine ⟨(hLsize x hy).trans ?_, plainRotation_ad (by linarith only [ht]) ha.inv,
      AdBound.mono ?_ ((hrot x hx).2 i hi (hi'.trans hm.le) hx₁ hx₂)⟩
    · exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring)
    · change 1 + 1 * rb.rotation i * _ ≤ 1 + t / 2
      unfold t
      linarith only [mul_le_mul_of_nonneg_left (plainAge_half hm hi') hθ.1.le]

end CoreLean.WilsonLoop

end
