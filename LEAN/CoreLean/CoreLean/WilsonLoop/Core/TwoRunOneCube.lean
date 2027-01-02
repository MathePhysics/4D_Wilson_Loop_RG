module

public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts
public import CoreLean.BlockInverseInst

/-!
# Close families of two runs with one cube

Two families of local factors, with the walks `(□, 0)` of one cube, are close on the torus if the
defect at each cube `□` is local near `□` and is bounded by the supremum of the block norms near `□`
(Supplement `lem:two-run-one-cube`; Core `lem:one-cube` for one run).

## Main statements

* `SeqDom.IsFull.dF_le_dist_div`: `d(x, z) ≤ 4 |x - z|_∞ / a_n` on a full sequence of the order `n`.
* `areCloseFamiliesAt_walkZ`: closeness from the locality and a supremum bound of the defects.
* `TwoRunWalkSetting.isClose_walkZ`: the same with the gain `(a₀/a_n)^a`, for one constant.

## Implementation notes

* The distance of the walk `(□, 0)` between two points of `□̃⁵` is at most `48 M_w`, so the factor
  `e^{-δ d_ω}` of (W1) costs a constant which depends on the block size `M_w` of the walks.  In
  `UniformlyOnTwoRuns` the constant may depend on it.

## References

* Supplement `def:two-run-families`, `lem:two-run-one-cube`.
* Core `lem:one-cube`, `def:walk-expansion`, `lem:distance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

/-- **The weighted distance on a full sequence** of the order `n` (Core `lem:distance`): all points
have at least the scale `n`, so `d(x, z) ≤ 4 |x - z|_∞ / a_n`. -/
theorem Lattices.SeqDom.IsFull.dF_le_dist_div {S : SeqDom} {n : ℕ} (h : S.IsFull n)
    (x z : Site (SequenceAverages.N0 S)) :
    S.dF x z ≤ 4 * dist (S.ef x) (S.ef z) / sp S.L S.k n := by
  have hsp : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  have h₁ := wdist_seg_le S.toContSeq.D (S.lift x) (S.dlift x z) n
    (fun _ _ ↦ by rw [S.D_Ω, h.Ω_eq_univ_of_le le_rfl]; trivial)
  rw [S.projT_lift, S.projT_lift_dlift, S.sum_abs_dlift, S.D_a] at h₁
  refine (ENNReal.toReal_le_of_le_ofReal (by have := eta_pos (k := S.k) S.Lpos; positivity)
    h₁).trans ?_
  have hd : dist (S.ef x) (S.ef z) = (Blocks.dinf x z : ℝ) * eta S.L S.k :=
    (dist_eq_norm _ _).trans (norm_emb_sub S.Lpos (N0_eq S) x z)
  have h4 : (Blocks.d1 x z : ℝ) ≤ 4 * Blocks.dinf x z := by exact_mod_cast S.d1_le_four_dinf x z
  rw [hd, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hsp.le)
  nlinarith [eta_pos (k := S.k) S.Lpos]

namespace WilsonLoop

variable {N : ℕ} {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM}
  {hR : 12 * A.L ≤ A.R} {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW : ℕ}
  {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂]

/-- **The distance of the walk `(□, 0)` on `□̃⁵`** is at most `48 M_w` in the torus setting. -/
theorem dist_walkZ_le (h : sh.IsTorusStep n) (q : DCube hD')
    {z z' : Site (SequenceAverages.N0 sh.fine)} (hz : z ∈ enl q.1 5) (hz' : z' ∈ enl q.1 5) :
    (walkZ hD' RW q).dist z z' ≤ 48 * (A.L : ℝ) ^ A.mM := by
  have hsp : 0 < sp sh.fine.L sh.fine.k (n + 1) := Lattices.sp_pos sh.fine.Lpos _
  refine (dist_single_le (walkZ_cubes q) (enl_mono q.1 (by norm_num) hz) z').trans
    ((h.isFull_fine.dF_le_dist_div z z').trans ((div_le_iff₀ hsp).2 ?_))
  have h₁ : dist (sh.fine.ef z) (cubeC hM' hR' (q := q.1)) ≤
      ((5 : ℕ) + 1 : ℝ) * sM sh.fine q.1.1 := hz
  have h₂ : dist (sh.fine.ef z') (cubeC hM' hR' (q := q.1)) ≤
      ((5 : ℕ) + 1 : ℝ) * sM sh.fine q.1.1 := hz'
  have h₃ := dist_triangle_right (sh.fine.ef z) (sh.fine.ef z') (cubeC hM' hR' (q := q.1))
  have hs : sM sh.fine q.1.1 = (A.L : ℝ) ^ A.mM * sp sh.fine.L sh.fine.k (n + 1) := by
    rw [h.scale_fine_eq q.2, sM]
    push_cast
    rfl
  rw [hs] at h₁ h₂
  push_cast at h₁ h₂
  linarith

open Classical in
/-- **Close families with one cube** (Supplement `lem:two-run-one-cube`; Core `lem:one-cube`): in
the torus setting, for the walks `(□, 0)` of the two runs, the families are `(ε, δ)`-close if at
each cube `q` of run A, with the same cube `q'` of run B, the defect reads its argument on `□̃⁵`,
vanishes outside `□̃⁵`, and has a block norm at most `ε a_n^p M` if `M` bounds the block norms of
the argument on `□̃⁵`.  The constant of (W3) is `e^{48 δ M_w}`. -/
theorem areCloseFamiliesAt_walkZ (h : sh.IsTorusStep n) {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
    {κ₂ : ObjKind (N := N) (S := A) E₂} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂}
    {Y : Set (Tor (ellT A.L A.mT))} {KA : DCube hD → Quad A N → E₁ →L[ℂ] E₂}
    {KB : DCube hD' → Quad sh.fine N → F₁ →L[ℂ] F₂} {ΦA : Quad A N} {ΦB : Quad sh.fine N} {p : ℤ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hκ : ∀ f y, 0 ≤ κ₁.blk ΦB.U f y)
    (hreads : ∀ q q', IsSameCube sh q.1 q'.1 → enl q'.1 9 ⊆ sh.fine.ef ⁻¹' Y → ∀ f f',
      κ₁.rest (enl q'.1 5) f = κ₁.rest (enl q'.1 5) f' →
      π₂ (KB q' ΦB f) - KA q ΦA (π₁ f) = π₂ (KB q' ΦB f') - KA q ΦA (π₁ f'))
    (hvan : ∀ q q', IsSameCube sh q.1 q'.1 → enl q'.1 9 ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A),
      y.1 ∉ enl q.1 5 → κ₂.blk ΦA.U (π₂ (KB q' ΦB f) - KA q ΦA (π₁ f)) y = 0)
    (hbound : ∀ q q', IsSameCube sh q.1 q'.1 → enl q'.1 9 ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A),
      y.1 ∈ enl q.1 5 → ∀ M, (∀ z : Bp sh.fine, z.1 ∈ enl q'.1 5 → κ₁.blk ΦB.U f z ≤ M) →
      κ₂.blk ΦA.U (π₂ (KB q' ΦB f) - KA q ΦA (π₁ f)) y ≤ ε * sp A.L A.k n ^ p * M) :
    AreCloseFamiliesAt sh κ₁ κ₂ π₁ π₂ Y (walkZ hD RW) KA (walkZ hD' RW) KB ΦA ΦB p
      (Real.exp (δ * (48 * (A.L : ℝ) ^ A.mM))) ε δ := by
  obtain ⟨e, he⟩ := h.exists_cubeEquiv (hD := hD) (hD' := hD')
  refine ⟨e, fun _ ↦ Real.exp (δ * (48 * (A.L : ℝ) ^ A.mM)), ⟨fun q ↦ ?_,
    fun _ ↦ (Real.exp_pos _).le, fun q r s hs ↦ ?_, fun q hX f f' hf ↦ ?_, fun q hX f y hy ↦ ?_,
    fun q hX f y z hz hy ↦ ?_⟩⟩
  · simp only [IsSameWalk, walkZ_cubes, List.forall₂_cons, he q, List.forall₂_nil_left_iff,
      and_self]
  · -- one index for each cube
    have hs₁ : s.card ≤ 1 := Finset.card_le_one.2 fun q₁ h₁ q₂ h₂ ↦ by
      have e₁ := hs q₁ h₁
      have e₂ := hs q₂ h₂
      rw [(first_last_single (walkZ_cubes _)).1] at e₁ e₂
      exact Subtype.ext ((Prod.mk.inj e₁).1.trans (Prod.mk.inj e₂).1.symm)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hs₁)
  · rw [X_single (walkZ_cubes (e q))] at hX
    rw [(first_last_single (walkZ_cubes (e q))).2] at hf
    exact hreads q (e q) (he q) hX f f' hf
  · rw [X_single (walkZ_cubes (e q))] at hX
    rw [(first_last_single (walkZ_cubes q)).1] at hy
    exact hvan q (e q) (he q) hX f y hy
  · rw [X_single (walkZ_cubes (e q))] at hX
    rw [(first_last_single (walkZ_cubes q)).1] at hy
    have hz' : z.1 ∈ enl (e q).1 5 := ((he q).mem_enl_iff_of_ef_eq 5 hz).2 hy
    have hp : 0 < sp A.L A.k n ^ p := zpow_pos (Lattices.sp_pos A.Lpos n) p
    rw [(first_last_single (walkZ_cubes (e q))).2, h.vectorBlockSpacing_eq]
    refine (oneCube_bound (hκ f) hδ (fun z z' hz hz' ↦ dist_walkZ_le (RW := RW) h (e q) hz hz')
      hz' (mul_nonneg hε hp.le) (hbound q (e q) (he q) hX f y hy)).trans_eq ?_
    simp only [zero_add]
    ring

/-- **Close families with one cube, with the gain `(a₀/a_n)^a`** (Supplement
`lem:two-run-one-cube`), at the rate `1`: the constant `C` bounds that of the defects and the number
`e^{48 M_w}`. -/
theorem TwoRunWalkSetting.isClose_walkZ {W : TwoRunWalkSetting N}
    {κ₁ : ObjKind (N := N) (S := W.sh.fine) F₁}
    {κ₂ : ObjKind (N := N) (S := W.A) E₂} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂}
    {KA : DCube W.hD → Quad W.A N → E₁ →L[ℂ] E₂}
    {KB : DCube W.hD' → Quad W.sh.fine N → F₁ →L[ℂ] F₂} {p : ℤ} {C a : ℝ}
    (hC : Real.exp (48 * (W.A.L : ℝ) ^ W.A.mM) ≤ C) (hκ : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hreads : ∀ q q', IsSameCube W.sh q.1 q'.1 → enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ f f',
      κ₁.rest (enl q'.1 5) f = κ₁.rest (enl q'.1 5) f' →
      π₂ (KB q' W.Φ f) - KA q W.ΦA (π₁ f) = π₂ (KB q' W.Φ f') - KA q W.ΦA (π₁ f'))
    (hvan : ∀ q q', IsSameCube W.sh q.1 q'.1 → enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ f (y : Bp W.A), y.1 ∉ enl q.1 5 →
      κ₂.blk W.ΦA.U (π₂ (KB q' W.Φ f) - KA q W.ΦA (π₁ f)) y = 0)
    (hbound : ∀ q q', IsSameCube W.sh q.1 q'.1 → enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ f (y : Bp W.A), y.1 ∈ enl q.1 5 → ∀ M,
      (∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → κ₁.blk W.Φ.U f z ≤ M) →
      κ₂.blk W.ΦA.U (π₂ (KB q' W.Φ f) - KA q W.ΦA (π₁ f)) y ≤
        C * W.gain ^ a * sp W.A.L W.A.k W.n ^ p * M) :
    W.IsClose κ₁ κ₂ π₁ π₂ (walkZ W.hD RW) KA (walkZ W.hD' RW) KB p C a 1 :=
  have hε : 0 ≤ C * W.gain ^ a :=
    mul_nonneg ((Real.exp_pos _).le.trans hC) (Real.rpow_nonneg W.gain_pos.le _)
  (areCloseFamiliesAt_walkZ W.torus hε zero_le_one (hκ _) hreads hvan hbound).mono hκ
    (by rwa [one_mul]) hε le_rfl le_rfl

end WilsonLoop
end CoreLean
