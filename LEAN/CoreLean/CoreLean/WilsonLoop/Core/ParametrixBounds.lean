module

public import CoreLean.BIP2
public import CoreLean.SRFam
public import CoreLean.BlockInverseIV
public import CoreLean.WilsonLoop.Core.TwoRunCloseErrorTerms

/-!
# The bounds of the parametrix of the block inverse

The families of the parametrix of `(𝒴 + 𝒵)⁻¹` of one run (Core `lem:block-inverse-walks`(iii), (iv))
at one quadruple: the terms `h̄_□Γ_□h̄_□` and the error terms `Θ_κ`.  The local inverses `Γ_□` are
assumed to have block bounds, and all layers have one scale.

## Main definitions

* `errSmallness`: the small factor of the error terms.
* `localInvK`, `errInvK`: the families `h̄_□Γ_□h̄_□` and `(Θ_κ)`.

## Main statements

* `isWalkFamily_Aterm`: the family `𝒴 ⊕ 𝒵`.
* `hasWalkBounds_Γsh`, `hasWalkBounds_errInvK`: the bounds of the two families.
* `tendsto_errSmallness`: the small factor tends to zero as the walk cubes grow.
* `biPK_parSplit`, `biPW_parSplit`: the family of the inverse consists of the `h̄_□Γ_□h̄_□` and of
  their products `h̄_□Γ_□h̄_□Θ_{κ₁}⋯Θ_{κₘ}` with the chains of the error terms.

## Implementation notes

* Unlike in `WalkFamilies.block_inverse_iv` (Core `lem:block-inverse-walks`(iv)) the bounds are
  those at one quadruple, which is admissible on a set.  The bounds of the local inverses are needed
  for the cubes of that set only.  So neither holomorphy nor covariance enters.
* The cubes of the walks of `𝒴` have radii at most `2`.

## References

* Core `lem:block-inverse-walks`, `lem:parametrix-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity

/-- **The small factor of the error terms** of the parametrix (Core `lem:parametrix-walks`(i), the
factor `C_hL/(δM_w) + τ`), for the walk cubes of the size `M_w = L^m`. -/
def errSmallness (L m : ℕ) (δ : ℝ) : ℝ :=
  Cpu L * (L : ℝ) ^ 2 * L / (δ * (L : ℝ) ^ m) + Real.exp (-(8 * δ * (L : ℝ) ^ m))

theorem errSmallness_nonneg (L m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ errSmallness L m δ := by
  have := Cpu_nonneg L
  unfold errSmallness
  positivity

/-- The error terms are small for large walk cubes (Core `lem:parametrix-walks`(i)). -/
theorem tendsto_errSmallness {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun m ↦ errSmallness L m δ) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)
  have h := ((hpow.const_mul_atTop hδ).const_div_atTop (Cpu L * (L : ℝ) ^ 2 * L)).add
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hpow.const_mul_atTop (by positivity : 0 < 8 * δ)))
  rwa [add_zero] at h

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
  {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX n : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)
  {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond S → Matrix (Fin N) (Fin N) ℂ)) (ω : I → RWalk hD RW)

/-! ### The families -/

/-- **The family `h̄_□Γ_□h̄_□`** of the parametrix of the block inverse (Core
`lem:block-inverse-walks`(iii)). -/
def localInvK (q : DCube hD) (Ψ : Quad S N) : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  (hMul (biHbar hD q.1)).comp ((Γsh hD RW hG γb K ω q.1 Ψ).comp (hMul (biHbar hD q.1)))

/-- **The family `(Θ_κ)` of the error terms** of the parametrix of the block inverse (Core
`lem:parametrix-walks`(i), `lem:block-inverse-walks`(iii)). -/
def errInvK (k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX) (Ψ : Quad S N) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  (errOp (Aterm hD hG γb K k.1.1 Ψ) (biHbar hD k.1.2.1.1) (biSsq hD k.1.2.1.1) k.1.2.2).comp
    ((Γsh hD RW hG γb K ω k.1.2.1.1 Ψ).comp (hMul (biHbar hD k.1.2.1.1)))

/-- **The terms of the inverse** (Core `lem:parametrix-walks`(ii)) are `h̄_□Γ_□h̄_□` and their
products with the chains of the error terms. -/
theorem biPK_parSplit (x : DCube hD ⊕ ParProdIdx (biW1 hD RW RX hRXW) (biErrW hD hRXW ω)) :
    biPK hG hD hRXW γb K ω (parSplit (biW1 hD RW RX hRXW) (biErrW hD hRXW ω) x) =
      Sum.elim (localInvK hG hD γb K ω) (WalkFamilies.prodK (ω := biW1 hD RW RX hRXW)
        (ω' := serW (biErrW hD hRXW ω)) (localInvK hG hD γb K ω)
          (serK (ω := biErrW hD hRXW ω) (errInvK hG hD γb K ω))) x := by
  have hΓ (q : DCube hD) (Ψ : Quad S N) :
      biGam hG hD RW γb K ω q.1 Ψ = Γsh hD RW hG γb K ω q.1 Ψ := ite_eq_left q.2
  funext Ψ
  have hΘ (k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX) := theta_eq (Aterm hD hG γb K k.1.1 Ψ)
    ((biGam hG hD RW γb K ω k.1.2.1.1 Ψ).comp (biHop hD k.1.2.1.1)) (biHbar hD k.1.2.1.1)
    (biSsq hD k.1.2.1.1) k.1.2.2
  have hfold (l : List (ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX)) := congrArg
    (fun F ↦ l.foldr F (ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ)))
    (funext fun k ↦ funext fun T ↦ congrArg (fun E ↦ E.comp T) ((hΘ k).trans (by rw [hΓ])))
  rcases x with q | x
  · change ((biHop hD q.1).comp ((biGam hG hD RW γb K ω q.1 Ψ).comp (biHop hD q.1))).comp
      (ContinuousLinearMap.id ℂ _) = _
    rw [ContinuousLinearMap.comp_id, hΓ]
    rfl
  · refine (congrArg (ContinuousLinearMap.comp _) (hfold x.1.2.1)).trans ?_
    change ((biHop hD x.1.1.1).comp ((biGam hG hD RW γb K ω x.1.1.1 Ψ).comp
      (biHop hD x.1.1.1))).comp _ = _
    rw [hΓ]
    rfl

/-- The walks of the terms of the inverse (Core `lem:parametrix-walks`(ii)). -/
theorem biPW_parSplit (x : DCube hD ⊕ ParProdIdx (biW1 hD RW RX hRXW) (biErrW hD hRXW ω)) :
    biPW hD hRXW ω (parSplit (biW1 hD RW RX hRXW) (biErrW hD hRXW ω) x) =
      Sum.elim (biW1 hD RW RX hRXW) (prodW (biW1 hD RW RX hRXW) (serW (biErrW hD hRXW ω))) x := by
  rcases x with q | x
  · exact parWalk_inl _ _ q
  · exact parWalk_inr _ _ x

/-! ### The bounds -/

variable {hD} {K ω} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B CΓ δ : ℝ} {b : I → ℝ}
  {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}

omit [Fact (S.IsWide ΩD)] in
/-- **The family `𝒴 ⊕ 𝒵`** (Core `lem:block-inverse-walks`(iii), (a)). -/
theorem isWalkFamily_Aterm (hγb : 0 ≤ γb) (hδ : 0 ≤ δ)
    (hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 2 δ ω b K) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (B + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) 2 δ
      (Awalk hD RW ω) (Sum.elim b fun _ ↦ (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2)
      (Aterm hD hG γb K) :=
  hK.sumElim (zop_family hG hγb hD (L_le_RM hR) hRM₂ 𝔔 (walkZ hD RW) walkZ_cubes hδ)

/-- **The terms outside of `I_□`** are small on the bonds of `□` (Core
`lem:block-inverse-walks`(iii), (b)): their walks are long. -/
theorem entry_restr_Aterm_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hγb : 0 ≤ γb) (hδ : 0 ≤ δ)
    (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 2 δ ω b K)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 X Φ) (q : DCube hD) (ι : I ⊕ DCube hD)
    (hι : ι ∉ Isq hD RW ω q.1) (hX : (Awalk hD RW ω ι).X ⊆ X) (c c' : LBond S)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖entry ((restrBonds (biSsq hD q.1)).comp
        ((Aterm hD hG γb K ι Φ).comp (restrBonds (biSsq hD q.1)))) c c' Z‖ ≤
      Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) *
        Sum.elim b (fun _ ↦ (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) ι *
          vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
            Real.exp (-(δ / 2 * (Awalk hD RW ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hT : ∀ c ∈ biSsq hD q.1, cm c ∈ enl q.1 0 := fun c hc ↦
    (mem_sBonds_sq0 (by rwa [biSsq, ite_eq_left q.2] at hc)).2
  rcases ι with i | q'
  · exact long_restr_entry_le2 (L_le_RM hR) hsepR hδ hK hrad q.2 _ hT i hι Φ (hΦ.mono hX) c c' Z
  · have hout : ¬ enl q'.1 9 ⊆ enl q.1 (32 * S.L) := fun h ↦ hι (by
      change (walkZ hD RW q').X ⊆ _
      rwa [X_single (walkZ_cubes q')])
    have ha := zpow_pos (vectorBlockSpacing_pos S (cm c)) 2
    refine (congrArg norm (zop_restr_entry hG γb hsepR q.2 q'.2 hout _ hT c c' Z)).trans_le ?_
    rw [norm_zero, Sum.elim_inr]
    positivity

/-- **The local inverses map data on `□` to data on `□`** (Core `lem:block-inverse-walks`(ii)). -/
theorem Γsh_hMul_apply_eq_zero (hS : S.IsFull n) (hn : 1 ≤ n) (q : DCube hD) {h : LBond S → ℝ}
    (hh : ∀ c, cm c ∉ enl q.1 0 → h c = 0) (f : LBond S → Matrix (Fin N) (Fin N) ℂ) {c : LBond S}
    (hc : cm c ∉ enl q.1 0) : Γsh hD RW hG γb K ω q.1 Φ (hMul h f) c = 0 := by
  have hf : restrBonds (sBonds (sq0 (ΩD := ΩD) q.1)) (hMul h f) = hMul h f := by
    funext c
    rw [restr_apply]
    split_ifs with hc
    · rfl
    · rw [hMul_apply, hh c fun h₀ ↦ hc ((hS.mem_sBonds_iff hn).2 h₀)]
      simp
  have h₁ := restrBonds_gamOf_apply (T := sBonds (sq0 (ΩD := ΩD) q.1))
    (F := Fsh hD RW hG γb K ω q.1 Φ)
    (by rw [Fsh, ← ContinuousLinearMap.comp_assoc, restr_idem]) hf
  have h₂ := congrFun h₁ c
  rw [restr_apply, ite_eq_right fun h₀ ↦ hc ((hS.mem_sBonds_iff hn).1 h₀)] at h₂
  exact h₂.symm

/-- The partition of unity of the parametrix has values in `[-1, 1]` on the bonds.  This is
`hWDir_abs_le` for `biHbar`, with the width of the region as the instance `Fact (S.IsWide ΩD)`.  The
instance of `hWDir_abs_le` is stated with `SFBounds.WideDom` and is not found for the finer run
`sh.fine`. -/
theorem abs_biHbar_le (q : Cube S hM hR) (c : LBond S) : |biHbar hD q c| ≤ 1 :=
  hWDir_abs_le hD (cm c)

/-- **The bounds of the families `g_□Γ_□h̄_□`** (Core `lem:block-inverse-walks`(ii)) for the
multiplications by numbers in `[-1, 1]`, if the local inverses have block bounds. -/
theorem hasWalkBounds_Γsh (hS : S.IsFull n) (hn : 1 ≤ n) (hCΓ : 0 ≤ CΓ) (hδ : 0 ≤ δ)
    (hΓ : ∀ q : DCube hD, enl q.1 (RX + 9) ⊆ X → HasBlockBound (dataKind S) (dataKind S) Φ.U
      (Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ) {g : DCube hD → LBond S → ℝ}
    (hg : ∀ q c, |g q c| ≤ 1) :
    HasWalkBounds (dataKind S) (dataKind S) X (biW1 hD RW RX hRXW)
      (fun q Ψ ↦ (hMul (g q)).comp ((Γsh hD RW hG γb K ω q.1 Ψ).comp (hMul (biHbar hD q.1)))) Φ
        (-2) CΓ δ fun _ ↦ CΓ :=
  hasWalkBounds_single (L_le_RM hR) (fun _ ↦ rfl) hg (fun q ↦ abs_biHbar_le q.1)
    (fun _ _ ↦ hWDir_zero_of_not_mem0 hD) hCΓ hδ (Γ := fun q ↦ Γsh hD RW hG γb K ω q.1) hΓ
    fun q _ f _ hc ↦ Γsh_hMul_apply_eq_zero hG γb hS hn q (fun _ ↦ hWDir_zero_of_not_mem0 hD) f hc

include hRXW in
/-- **The bounds of the error operators of the block inverse** (Core
`lem:block-inverse-walks`(iii)). -/
theorem hasWalkBounds_errOp_Aterm (hS : S.IsFull n) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hγb : 0 ≤ γb) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 2 δ ω b K)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 X Φ) :
    ∃ bX, HasWalkBounds (dataKind S) (dataKind S) X
      (fun k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX ↦ Awalk hD RW ω k.1.1)
      (fun k Ψ ↦ errOp (Aterm hD hG γb K k.1.1 Ψ) (biHbar hD k.1.2.1.1) (biSsq hD k.1.2.1.1)
        k.1.2.2) Φ 2 (8 * errSmallness S.L S.mM δ * (2 * countN2 S.L RW *
          (B + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2))) (δ / 2) bX := by
  have hA := isWalkFamily_Aterm hG γb hγb hδ.le hRM₂ hK
  have hC := Cpu_nonneg S.L
  refine ⟨_, hasWalkBounds_errOp (ω₁ := biW1 hD RW RX hRXW) hS hsep (fun _ ↦ rfl) hδ
    (by positivity) (by positivity : 0 ≤ Cpu S.L * (S.L : ℝ) ^ 2)
    (le_add_of_nonneg_right (Real.exp_pos _).le) hA hΦ (fun q c ↦ hWDir_mem_Icc q (cm c))
    (hWDir_lip_all hD) fun q ι hι hX c c' Z ↦ ?_⟩
  have ha := (zpow_pos (vectorBlockSpacing_pos S (cm c)) 2).le
  refine (entry_restr_Aterm_le hG γb hsep hγb hδ.le hrad hK hΦ q ι hι hX c c' Z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hA.b_nonneg ι)) ha)
        (Real.exp_pos _).le) (norm_nonneg _))

/-- **The error terms as products** of the error operators and the operators `Γ_□h̄_□` (Core
`lem:parametrix-walks`(i)). -/
def errProdIdx (hS : S.IsFull n) (k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX) :
    ProdIdx (fun k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX ↦ Awalk hD RW ω k.1.1)
      (biW1 hD RW RX hRXW) :=
  ⟨(k, k.1.2.1), linked_of_errIdx hS (ω₁ := biW1 hD RW RX hRXW) (fun _ ↦ rfl) k⟩

theorem errProdIdx_injective (hS : S.IsFull n) :
    Function.Injective (errProdIdx (ω := ω) hRXW hS) :=
  fun _ _ h ↦ congrArg (fun x ↦ x.1.1) h

/-- **The bounds of the error terms of the block inverse** (Core `lem:parametrix-walks`(i),
`lem:block-inverse-walks`(iii)). -/
theorem hasWalkBounds_errInvK (hS : S.IsFull n) (hn : 1 ≤ n)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hγb : 0 ≤ γb) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hCΓ : 0 ≤ CΓ) (hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : S.toContSeq.r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 2 δ ω b K)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 X Φ)
    (hΓ : ∀ q : DCube hD, enl q.1 (RX + 9) ⊆ X → HasBlockBound (dataKind S) (dataKind S) Φ.U
      (Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ) :
    ∃ bΘ, HasWalkBounds (dataKind S) (dataKind S) X (biErrW hD hRXW ω) (errInvK hG hD γb K ω) Φ 0
      (walkProductConst S.L RW (δ / 2) * (8 * errSmallness S.L S.mM δ * (2 * countN2 S.L RW *
        (B + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2)) * CΓ)) (δ / 4) bΘ := by
  obtain ⟨bX, hX⟩ := hasWalkBounds_errOp_Aterm hG (RX := RX) hRXW γb hS hsep hγb hδ hB hRM₂
    hrad hK hΦ
  have hκ := dataKind_blk_nonneg (N := N) S
  have hY := (hasWalkBounds_Γsh hG hRXW γb hS hn hCΓ hδ.le hΓ (g := fun _ _ ↦ 1)
    fun _ _ ↦ by simp).mono hκ le_rfl (half_le_self hδ.le)
  have hτ := errSmallness_nonneg S.L S.mM hδ.le
  have hN := countN2_nonneg S.L RW
  have h := (hX.prodK hsep (half_pos hδ) (by positivity : 0 ≤ δ / 4) (by linarith) (by linarith) hr
    (SeqDom.sp_pos S.Lpos n) (fun x ↦ by rw [vectorBlockSpacing_eq_sp, hS.sc_eq]) (by positivity)
    hCΓ hκ hY).comp_injective (errProdIdx_injective hRXW hS)
  rw [add_neg_cancel] at h
  simp only [hMul_one, ContinuousLinearMap.id_comp] at h
  exact ⟨_, h⟩

end CoreLean.WilsonLoop
