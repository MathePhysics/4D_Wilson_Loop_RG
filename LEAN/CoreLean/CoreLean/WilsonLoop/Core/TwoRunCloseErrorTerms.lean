module

public import CoreLean.ParametrixI
public import CoreLean.WilsonLoop.Core.CubeBlockCentres
public import CoreLean.WilsonLoop.Core.TwoRunCloseLocalInverse
public import CoreLean.WilsonLoop.Core.TwoRunCloseSeries

/-!
# The error terms of the parametrix of two runs

The error operators of the parametrix (`WalkFamilies.errOp`), `-[𝒜_ι, h̄_□]` and `-h̄_□1_□𝒜_ι1_□`,
are families of walk terms with the walks of `𝒜_ι`.  They are small in each run, as the partition
functions vary slowly and as the terms of the second kind have long walks.  The families of two runs
are close if those of `𝒜` are.

## Main definitions

* `errIdxEquiv`: the indices of the error terms of the two runs correspond.

## Main statements

* `IsSameWalk.X_subset_enl_iff`: the same walks lie in the same cubes.
* `hasWalkBounds_errOp`: the bounds of the error operators of one run.
* `HasDefectBounds.errOp`: the error operators of close families are close.

## Implementation notes

* The error operators are linear in `𝒜`, and `Π` carries the multiplications and the restrictions of
  the two runs to each other.  So the defect of an error operator is made of that of `𝒜` by the same
  operations (`rowMap_errOp_sub`), and it has the bound `2ε`, without the small factor.
* The indices of the error terms are linked by sites, those of the products by points of `𝐁`.  Where
  all layers have one scale this is the same (`SeqDom.IsFull.linked_iff`).

## References

* Supplement `lem:two-run-calculus`(ii), `def:two-run-families`.
* Core `lem:parametrix-walks`(i), `lem:block-inverse-walks`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies IsLocalShift

variable {N : ℕ}

/-! ### The error operators of one run -/

section OneRun

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW rs n : ℕ} {I : Type} {ω : I → RWalk hD RW}
  {Isq : Cube S hM hR → Set I} {ω₁ : DCube hD → RWalk hD RW}

/-- The walk of `𝒜_ι` is linked to the walk `((□, r_*))` of an index `(ι, □)` of the error terms
(Core `lem:parametrix-walks`(i)). -/
theorem linked_of_errIdx (hS : S.IsFull n) (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, rs)])
    (k : ErrIdx ω Isq rs) : (ω k.1.1).Linked (ω₁ k.1.2.1) :=
  hS.linked_iff.2 (errJun ω Isq rs ω₁ hω₁ k)

/-- **(W3) for the indices of the error terms** (Core `lem:parametrix-walks`(i)): for each `ι` there
are at most `2N''` pairs of a cube and a kind. -/
theorem hasFibreMajorant_errIdx (hS : S.IsFull n) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, rs)]) {b : I → ℝ} {B : ℝ}
    (hb : HasFibreMajorant (fun ι ↦ (ω ι).key) b B) :
    HasFibreMajorant (fun k : ErrIdx ω Isq rs ↦ (ω k.1.1).key) (fun k ↦ b k.1.1)
      (2 * countN2 S.L RW * B) := by
  classical
  have h₂ : HasFibreMajorant (fun x : DCube hD × Bool ↦ (ω₁ x.1).key) (fun _ ↦ 1) 2 := by
    refine ⟨fun _ ↦ zero_le_one, zero_le_two, fun k s hs ↦ ?_⟩
    have hcard : s.card ≤ (Finset.univ : Finset Bool).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
      rintro ⟨q, t⟩ hx ⟨q', t'⟩ hy rfl
      have h := (hs _ hx).trans (hs _ hy).symm
      simp only [RWalk.key, (first_last_single_r (hω₁ _)).1, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) rfl
    rw [Finset.sum_const, nsmul_one]
    exact_mod_cast hcard
  have h := HasFibreMajorant.linkedPair (f := fun k : ErrIdx ω Isq rs ↦ k.1)
    (countN2_nonneg S.L RW) Subtype.val_injective
    (fun ι ↦ ⟨linkKeys (ω ι), card_linkKeys_le hsep _, fun k hk ↦ by
      subst hk; exact key_mem_linkKeys (linked_of_errIdx hS hω₁ k)⟩) hb h₂
  simp only [mul_one] at h
  exact h.mono (by ring_nf; rfl)

variable [NeZero N]

/-- The error operator reads its argument where the operator does (Core
`lem:parametrix-walks`(i)). -/
theorem errOp_eq_rest {T : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)} {X : Set (Site (SequenceAverages.N0 S))}
    (hT : ∀ f, T f = T ((dataKind S).rest X f)) (h : LBond S → ℝ) (s : Set (LBond S)) (t : Bool)
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    errOp T h s t f = errOp T h s t ((dataKind S).rest X f) := by
  cases t
  · change -(T (hMul h f) - hMul h (T f)) =
      -(T (hMul h ((dataKind S).rest X f)) - hMul h (T ((dataKind S).rest X f)))
    rw [hT (hMul h f), rest_hMul, ← hT f]
  · change -(hMul h (restrBonds s (T (restrBonds s f)))) =
      -(hMul h (restrBonds s (T (restrBonds s ((dataKind S).rest X f)))))
    rw [hT (restrBonds s f), ← restr_rest]

/-- **The error operators of one run are small** (Core `lem:parametrix-walks`(i)): the commutators
by the Lipschitz bound of `h̄_□`, the cut operators by the hypothesis `hlong` on the terms outside
of `I_□`.  The bounds are those at one quadruple. -/
theorem hasWalkBounds_errOp (hS : S.IsFull n) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, rs)]) {G : GaugeGroup N}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ Ch τ : ℝ} {p : ℤ} (hδ : 0 < δ)
    (hB : 0 ≤ B) (hCh : 0 ≤ Ch) (hτ : Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) ≤ τ) {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 X Φ) {h : Cube S hM hR → LBond S → ℝ}
    (hh : ∀ q c, 0 ≤ h q c ∧ h q c ≤ 1)
    (hLip : ∀ q c c', |h q c - h q c'| ≤
      Ch * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM)
    {s : Cube S hM hR → Set (LBond S)}
    (hlong : ∀ (q : DCube hD) (ι : I), ι ∉ Isq q.1 → (ω ι).X ⊆ X → ∀ c c' Z,
      ‖entry ((restrBonds (s q.1)).comp ((K ι Φ).comp (restrBonds (s q.1)))) c c' Z‖ ≤
        τ * b ι * vectorBlockSpacing S (cm c) ^ p *
          Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) :
    HasWalkBounds (dataKind S) (dataKind S) X (fun k : ErrIdx ω Isq rs ↦ ω k.1.1)
      (fun k Ψ ↦ errOp (K k.1.1 Ψ) (h k.1.2.1.1) (s k.1.2.1.1) k.1.2.2) Φ p
      (8 * τ * (2 * countN2 S.L RW * B)) (δ / 2) fun k ↦ 8 * τ * b k.1.1 := by
  have hRM := L_le_RM hR
  have hτ₀ : 0 ≤ τ := by
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    exact (by positivity : 0 ≤ Ch * S.L / (δ * (S.L : ℝ) ^ S.mM)).trans hτ
  have hmaj := hasFibreMajorant_errIdx (Isq := Isq) hS hsep hω₁
    ((hasFibreMajorant_key_iff hK.b_nonneg hB).2 hK.majorant)
  have hbound (k : ErrIdx ω Isq rs) (hX : (ω k.1.1).X ⊆ X) :=
    bound_of_Bound (errTerm_bound hRM (ω k.1.1) Φ.U
      (errOp (K k.1.1 Φ) (h k.1.2.1.1) (s k.1.2.1.1) k.1.2.2) (K k.1.1 Φ)
      (mul_nonneg hτ₀ (hK.b_nonneg k.1.1)) le_rfl
      (fun c c' Z h₀ ↦ errOp_entry_zero _ _ _ _ c c' Z h₀)
      (fun c c' Z hc ↦ entry_eq_zero_of_reads _ _ (hK.reads_last k.1.1 Φ (hΦ.mono hX)) c c' hc Z)
      (fun c c' Z hc ↦ entry_eq_zero_of_out hRM Φ.U _ _
        (hK.vanishes_first k.1.1 Φ (hΦ.mono hX)) c c' hc Z) fun c c' Z ↦ by
          refine (errOp_entry_le _ _ _ _ hCh (hK.b_nonneg _) hδ hτ₀ _ (dF_le_dist (ω k.1.1))
            (hh _) (hLip _) (entry_le_of_family hRM hK k.1.1 Φ (hΦ.mono hX))
            (fun hk ↦ hlong k.1.2.1 k.1.1 (k.2.2 hk) hX) c c' Z).trans ?_
          have ha := (zpow_pos (vectorBlockSpacing_pos S (cm c)) p).le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ ha) (Real.exp_pos _).le) (norm_nonneg _)
          split_ifs
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_right hτ (hK.b_nonneg _))
  refine ⟨fun k ↦ mul_nonneg (mul_nonneg (by norm_num) hτ₀) (hK.b_nonneg _), fun q r t ht ↦ ?_,
    fun k hX ↦ errOp_eq_rest (hK.reads_last k.1.1 Φ (hΦ.mono hX)) _ _ _, fun k hX ↦ (hbound k hX).1,
    fun k hX f y hy ↦ ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hasFibreMajorant_key_iff
      (ω := fun k : ErrIdx ω Isq rs ↦ ω k.1.1) hmaj.nonneg hmaj.bound_nonneg).1 hmaj q r t ht)
      (mul_nonneg (by norm_num) hτ₀)
  · rw [mul_assoc (8 : ℝ)]
    exact (hbound k hX).2 f y hy

end OneRun

/-! ### The error operators of two runs -/

section TwoRuns

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
  {hD' : GridDirichlet sh.fine hM hR ΩD} {RW rs : ℕ} {I J : Type} {ω : I → RWalk hD RW}
  {ω' : J → RWalk hD' RW}

/-- **The same walks lie in the same cubes** (Supplement `def:two-run-families`; the sets `I_□` of
Core `lem:block-inverse-walks`(ii)). -/
theorem IsSameWalk.X_subset_enl_iff {ω : RWalk hD RW} {ω' : RWalk hD' RW} (h : IsSameWalk sh ω ω')
    {q : Cube A hM hR} {q' : Cube sh.fine hM hR} (hq : IsSameCube sh q q') (r : ℕ) :
    ω'.X ⊆ enl q' r ↔ ω.X ⊆ enl q r := by
  set Z : Set (Tor (ellT A.L A.mT)) :=
    {y | dist y (cubeC (S := A) hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM A q.1}
  have hZ : enl q' r = sh.fine.ef ⁻¹' Z := Set.ext (hq.mem_enl_iff r)
  refine ⟨fun hX ↦ h.X_subset (Y := Z) (hZ ▸ hX), fun hX y hy ↦ ?_⟩
  simp only [RWalk.X, Set.mem_iUnion, exists_prop] at hy
  obtain ⟨c', hc', hyc⟩ := hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  have hi' : i < ω.cubes.length := h.length_eq ▸ hi
  obtain ⟨hcc, hr⟩ := h.get hi' hi
  simp only [List.get_eq_getElem] at hcc hr
  obtain ⟨x, hx⟩ := sh.exists_dist_ef_lt y
  rw [hr, hcc.mem_enl_iff] at hyc
  refine (hq.mem_enl_iff r y).2 ((isCellBall_enl q r).dist_le_of_site hx (hX ?_))
  simp only [RWalk.X, Set.mem_iUnion, exists_prop]
  exact ⟨_, List.getElem_mem hi', (isCellBall_enl _ _).dist_le hx hyc⟩

/-- **The indices of the error terms of the two runs correspond** (Supplement
`lem:two-run-calculus`(ii); Core `lem:parametrix-walks`(i)). -/
def errIdxEquiv (hn : sh.IsTorusStep n) {e : I ≃ J} (he : ∀ ι, IsSameWalk sh (ω ι) (ω' (e ι)))
    {eD : DCube hD ≃ DCube hD'} (heD : ∀ q, IsSameCube sh q.1 (eD q).1)
    {Isq : Cube A hM hR → Set I} {Isq' : Cube sh.fine hM hR → Set J}
    (hI : ∀ (q : DCube hD) ι, e ι ∈ Isq' (eD q).1 ↔ ι ∈ Isq q.1) (hrs : rs ≤ RW) :
    ErrIdx ω Isq rs ≃ ErrIdx ω' Isq' rs :=
  (e.prodCongr (eD.prodCongr (Equiv.refl Bool))).subtypeEquiv fun k ↦ by
    have h₁ : IsSameWalk sh (walk1 hD RW k.2.1.1 k.2.1.2 rs hrs)
        (walk1 hD' RW (eD k.2.1).1 (eD k.2.1).2 rs hrs) := .cons ⟨heD k.2.1, rfl⟩ .nil
    refine and_congr ?_ (imp_congr_right fun _ ↦ (hI _ _).not.symm)
    have h := (he k.1).linked_iff hn.E_eq h₁
    rw [hn.isFull.linked_iff, hn.isFull_fine.linked_iff] at h
    rw [Set.inter_comm]
    refine h.symm.trans ?_
    rw [Set.inter_comm]
    rfl

variable [NeZero N] {K : I → Quad A N → (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond A → Matrix (Fin N) (Fin N) ℂ)}
  {K' : J → Quad sh.fine N → (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}
  {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {p : ℤ} {B ε δ : ℝ}
  {e : I ≃ J} {d : I → ℝ} (hE : sh.E = Set.univ)

/-- **The defect of an error operator** is made of that of the operator by the same operations
(Supplement `lem:two-run-calculus`(ii)). -/
theorem rowMap_errOp_sub {T : (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond A → Matrix (Fin N) (Fin N) ℂ)}
    {T' : (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)} {h : LBond A → ℝ} {h' : LBond sh.fine → ℝ}
    (hh : ∀ c, h' (sh.layerBond hE c) = h c) {s : Set (LBond A)} {s' : Set (LBond sh.fine)}
    (hs : ∀ c, sh.layerBond hE c ∈ s' ↔ c ∈ s) (t : Bool)
    (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowMap hE (errOp T' h' s' t f) - errOp T h s t (sh.rowMap hE f) =
      if t then -(hMul h (restrBonds s (sh.rowMap hE (T' (restrBonds s' f)) -
        T (sh.rowMap hE (restrBonds s' f)))))
      else hMul h (sh.rowMap hE (T' f) - T (sh.rowMap hE f)) -
        (sh.rowMap hE (T' (hMul h' f)) - T (sh.rowMap hE (hMul h' f))) := by
  cases t
  · change sh.rowMapEquiv hE (-(T' (hMul h' f) - hMul h' (T' f))) -
      -(T (hMul h (sh.rowMap hE f)) - hMul h (T (sh.rowMap hE f))) = _
    rw [map_neg, map_sub, rowMapEquiv_apply, rowMapEquiv_apply, rowMap_hMul hE hh,
      rowMap_hMul hE hh, map_sub (hMul h)]
    simp only [Bool.false_eq_true, ite_false]
    abel
  · change sh.rowMapEquiv hE (-(hMul h' (restrBonds s' (T' (restrBonds s' f))))) -
      -(hMul h (restrBonds s (T (restrBonds s (sh.rowMap hE f))))) = _
    rw [map_neg, rowMapEquiv_apply, rowMap_hMul hE hh, rowMap_restrBonds hE hs,
      rowMap_restrBonds hE hs, ite_eq_left rfl, map_sub, map_sub]
    abel

/-- **The error operators of close families are close** (Supplement `lem:two-run-calculus`(ii); Core
`lem:parametrix-walks`(i)), with twice the numbers. -/
theorem HasDefectBounds.errOp (hn : sh.IsTorusStep n) (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (H : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K
      ω' K' Φ Φ' p B ε δ e d) {eD : DCube hD ≃ DCube hD'} (heD : ∀ q, IsSameCube sh q.1 (eD q).1)
    {Isq : Cube A hM hR → Set I} {Isq' : Cube sh.fine hM hR → Set J}
    (hI : ∀ (q : DCube hD) ι, e ι ∈ Isq' (eD q).1 ↔ ι ∈ Isq q.1) (hrs : rs ≤ RW)
    {h : Cube A hM hR → LBond A → ℝ} {h' : Cube sh.fine hM hR → LBond sh.fine → ℝ}
    (hh : ∀ (q : DCube hD) c, h' (eD q).1 (sh.layerBond hE c) = h q.1 c) (hh₁ : ∀ q c, |h q c| ≤ 1)
    (hh₁' : ∀ q c, |h' q c| ≤ 1) {s : Cube A hM hR → Set (LBond A)}
    {s' : Cube sh.fine hM hR → Set (LBond sh.fine)}
    (hs : ∀ (q : DCube hD) c, sh.layerBond hE c ∈ s' (eD q).1 ↔ c ∈ s q.1) :
    HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (fun k : ErrIdx ω Isq rs ↦ ω k.1.1)
      (fun k Ψ ↦ WalkFamilies.errOp (K k.1.1 Ψ) (h k.1.2.1.1) (s k.1.2.1.1) k.1.2.2)
      (fun k : ErrIdx ω' Isq' rs ↦ ω' k.1.1)
      (fun k Ψ ↦ WalkFamilies.errOp (K' k.1.1 Ψ) (h' k.1.2.1.1) (s' k.1.2.1.1) k.1.2.2) Φ Φ' p
      (2 * (2 * countN2 A.L RW * B)) ε δ (errIdxEquiv hn H.walk heD hI hrs)
      fun k ↦ 2 * d k.1.1 := by
  have hκ := (dataKind_isContinuousBlockSeminorm (N := N) (S := A)).hasSeminormBlocks
  have hu := dataKind_blk_nonneg (N := N) sh.fine Φ'.U
  have hmaj := hasFibreMajorant_errIdx (Isq := Isq) (rs := rs)
    (ω₁ := fun q ↦ walk1 hD RW q.1 q.2 rs hrs) hn.isFull hsep (fun _ ↦ rfl)
    ((hasFibreMajorant_key_iff H.nonneg hB).2 H.majorant)
  have hdef (k : ErrIdx ω Isq rs) := rowMap_errOp_sub hE (T := K k.1.1 Φ) (T' := K' (e k.1.1) Φ')
    (hh k.1.2.1) (hs k.1.2.1) k.1.2.2
  refine ⟨fun k ↦ H.walk k.1.1, fun k ↦ mul_nonneg zero_le_two (H.nonneg _), fun q r t ht ↦ ?_,
    fun k hX f f' hf ↦ ?_, fun k hX f y hy ↦ ?_, fun k hX f y z hz hy ↦ ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hasFibreMajorant_key_iff
      (ω := fun k : ErrIdx ω Isq rs ↦ ω k.1.1) hmaj.nonneg hmaj.bound_nonneg).1 hmaj q r t ht)
      zero_le_two
  · refine (hdef k f).trans (Eq.trans ?_ (hdef k f').symm)
    have h₁ := H.reads_last k.1.1 hX f f' hf
    have h₂ := H.reads_last k.1.1 hX (hMul (h' (eD k.1.2.1).1) f) (hMul (h' (eD k.1.2.1).1) f') (by
      rw [rest_hMul, rest_hMul]
      exact congrArg _ hf)
    have h₃ := H.reads_last k.1.1 hX (restrBonds (s' (eD k.1.2.1).1) f)
      (restrBonds (s' (eD k.1.2.1).1) f') (by
        rw [← restr_rest, ← restr_rest]
        exact congrArg _ hf)
    rw [h₁, h₂, h₃]
  · refine (congrArg ((dataKind A).blk Φ.U · y) (hdef k f)).trans
      (le_antisymm ?_ (dataKind_blk_nonneg A _ _ y))
    split_ifs
    · rw [hκ.blk_neg]
      exact ((blk_hMul_le _ y (hh₁ _)).trans ((blk_restr_le _ _ _ y).trans_eq (one_mul _))).trans_eq
        (H.vanishes_first k.1.1 hX _ y hy)
    · rw [sub_eq_add_neg]
      refine (hκ.add_le _ _ _ y).trans ?_
      rw [hκ.blk_neg, H.vanishes_first k.1.1 hX _ y hy, add_zero]
      exact (blk_hMul_le _ y (hh₁ _)).trans_eq (H.vanishes_first k.1.1 hX _ y hy)
  · refine (congrArg ((dataKind A).blk Φ.U · y) (hdef k f)).trans_le ?_
    set β := ε * d k.1.1 * vectorBlockSpacing A y.1 ^ p with hβ
    have hβ₀ : 0 ≤ β := mul_nonneg (mul_nonneg hε (H.nonneg _))
      (zpow_pos (vectorBlockSpacing_pos A y.1) p).le
    have hker {g} (hg : ∀ m, (dataKind sh.fine).blk Φ'.U g m ≤ (dataKind sh.fine).blk Φ'.U f m) :
        (dataKind A).blk Φ.U (sh.rowMap hE (K' (e k.1.1) Φ' g) - K k.1.1 Φ (sh.rowMap hE g)) y ≤
          β * (ω' (e k.1.1)).kernelSum δ 5 ((dataKind sh.fine).blk Φ'.U f) z.1 :=
      (H.blk_le hε (dataKind_blk_nonneg sh.fine) hX g hz).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hg m) (Real.exp_pos _).le) hβ₀)
    have hk : 0 ≤ β * (ω' (e k.1.1)).kernelSum δ 5 ((dataKind sh.fine).blk Φ'.U f) z.1 :=
      mul_nonneg hβ₀ (RWalk.kernelSum_nonneg _ _ _ (hu f) _)
    refine le_trans ?_ (le_of_eq (show
      2 * (β * (ω' (e k.1.1)).kernelSum δ 5 ((dataKind sh.fine).blk Φ'.U f) z.1) = _ by
        rw [hβ, ← mul_assoc, ← mul_assoc, mul_left_comm 2 ε]; rfl))
    split_ifs
    · rw [hκ.blk_neg]
      refine ((blk_hMul_le _ y (hh₁ _)).trans ((blk_restr_le _ _ _ y).trans_eq (one_mul _))).trans
        ((hker fun m ↦ (blk_restr_le _ _ f m).trans_eq (one_mul _)).trans ?_)
      linarith
    · rw [sub_eq_add_neg]
      refine (hκ.add_le _ _ _ y).trans ?_
      rw [hκ.blk_neg, two_mul]
      exact add_le_add ((blk_hMul_le _ y (hh₁ _)).trans (hker fun _ ↦ le_rfl))
        (hker fun m ↦ blk_hMul_le f m (hh₁' _))

end TwoRuns

end CoreLean.WilsonLoop
