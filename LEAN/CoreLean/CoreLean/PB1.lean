import CoreLean.LW2b

/-! # `lem:perturbed-block-inverse`

BALABAN_CORE.tex, `lem:perturbed-block-inverse` (l. 10355–10363), with the products indexed by nonempty chains (FINDINGS
9 Dec, 07:15) and `Y⁻¹` the two-sided inverse of the shifted operator of `BlockInverseWalksStatementT`(iv). The family of
`Y⁻¹`, whose terms depend on `𝐔` only, is a family on `𝔔` where `(𝐔, 0, 0, 0) ∈ 𝔔_Y` (`IsWalkFamily.of_reset`, the remark
after `def:walk-expansion`). `(𝒲_κ) = (-𝒵_ιY⁻¹_κ)`: `lem:walk-expansion-product`(i) with `p' = -2`, constants
`(θ_ZY, 0, δ_D/2)`; (ii) with `c₁(½, δ_D/4)N''θ_ZY ≤ ½`: `(2θ_ZY, 0, δ_D/4)`; (i) with `p' = 0` and the family of `Y⁻¹`:
`(2c₁(¼, δ_D/4)N''C_invθ_ZY, -2, δ_D/8)`; the union with `Y⁻¹` has the constant `C_inv(1 + c₁(¼, δ_D/4))` since
`N''θ_ZY ≤ ½` (`c₁ ≥ 1`, `c1_ge_one'`). At an admissible quadruple, `1 + 𝒵Y⁻¹` has the inverse `Inv'` of the series and
`(Y + 𝒵)⁻¹ = Y⁻¹Inv' = Y⁻¹ + Y⁻¹(Inv' - 1)`.
* `IsWalkFamily.of_reset`, `RWalk.first_of_flatten`, `c1_ge_one'`, `PerturbedBlockInverseStatementT`,
  `perturbed_block_inverse_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma RWalk.first_of_flatten {X : Type*} (f : X → RWalk hD RW) {ω : RWalk hD RW} {l : List X} (hl : l ≠ [])
    (h : ω.cubes = (l.map fun x => (f x).cubes).flatten) : ω.first = (f (l.head hl)).first := by
  obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := ⟨l.head hl, l.tail, (List.cons_head_tail hl).symm⟩
  unfold RWalk.first
  simp only [h, List.map_cons, List.flatten_cons, List.head_cons]
  exact List.head_append_of_ne_nil (f x).ne

/-- `c₁(α, δ) ≥ 1`: `2²¹L⁸e^{2x}x^{-4} ≥ 2²¹·(2/3)`, since `e^{2x} ≥ (2x)⁴/4!`. -/
lemma c1_ge_one' (T : SeqDom) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) : 1 ≤ (T.toContSeq).c1 α δ := by
  change 1 ≤ 2 ^ 21 * (T.L : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4
  set x := α * δ with hx
  have hx0 : 0 < x := mul_pos hα hδ
  have hL : (1 : ℝ) ≤ (T.L : ℝ) ^ 8 := one_le_pow₀ (by exact_mod_cast T.Lpos)
  have he : (2 * x) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (2 * x) := Real.pow_div_factorial_le_exp _ (by positivity) 4
  have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at he
  have hxi : x⁻¹ ^ 4 * x ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow]
  have hk : 2 / 3 ≤ Real.exp (2 * x) * x⁻¹ ^ 4 := by
    have : (2 * x) ^ 4 / 24 * x⁻¹ ^ 4 = 2 / 3 := by
      rw [mul_pow, mul_div_right_comm, mul_assoc, mul_comm (x ^ 4), hxi]; norm_num
    rw [← this]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  calc (1 : ℝ) ≤ 2 ^ 21 * 1 * (2 / 3) := by norm_num
    _ ≤ 2 ^ 21 * (T.L : ℝ) ^ 8 * (Real.exp (2 * x) * x⁻¹ ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hk (by norm_num) (by positivity)
    _ = _ := by ring

/-- The first cube of a chain of the walks of `(𝒲_ι)`, `𝒲_ι = -𝒵_{ι₁}Y⁻¹_{ι₂}`. -/
lemma pbChain_first {IZ IY : Type} (ωZ : IZ → RWalk hD RW) (ωY : IY → RWalk hD RW) {l : List (ProdIdx ωZ ωY)}
    (hne : l ≠ []) (hch : l.IsChain fun a b => (prodW ωZ ωY a).Linked (prodW ωZ ωY b)) :
    (chainRW (prodW ωZ ωY) l hne hch).first = (ωZ (l.head hne).1.1).first := by
  obtain ⟨ι, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [chainRW_first]
  exact RWalk.first_of_append (prodW_cubes ωZ ωY ι)

/-- **The indices of the products** `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}` of `lem:perturbed-block-inverse`. -/
abbrev pbJP {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) : Type :=
  {w : IY × List (ProdIdx ωZ ωY) // w.2 ≠ [] ∧ (w.2.head?.elim True fun t => (ωY w.1).Linked (ωZ t.1.1)) ∧
    w.2.IsChain fun t t' => (ωY t.1.2).Linked (ωZ t'.1.1)}

/-- The chain of the walks of `(𝒲_ι)` of an index of the products. -/
def pbChainW {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) (w : pbJP ωY ωZ) : RWalk hD RW :=
  chainRW (prodW ωZ ωY) w.1.2 w.2.1 (lw_chain_linked ωZ ωY w.2.2.2)

lemma pbChainW_linked {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) (w : pbJP ωY ωZ) :
    (ωY w.1.1).Linked (pbChainW ωY ωZ w) := by
  refine (RWalk.linked_congr rfl (pbChain_first ωZ ωY w.2.1 _)).2 ?_
  have h := w.2.2.1
  rw [List.head?_eq_some_head w.2.1] at h
  exact h

/-- **The walks of the products** `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}`: the walk of `Y⁻¹_κ` composed with the chain. -/
def pbJPW {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) (w : pbJP ωY ωZ) : RWalk hD RW :=
  RWalk.compose (pbChainW_linked ωY ωZ w)

lemma pbJPW_cubes {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) (w : pbJP ωY ωZ) :
    (pbJPW ωY ωZ w).cubes =
      (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes).flatten := rfl

/-- **The terms of the family of `lem:perturbed-block-inverse`**: `Y⁻¹_κ` and `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}`,
`𝒲_ι = -𝒵_{ι₁}Y⁻¹_{ι₂}`. -/
abbrev pbK {IY IZ : Type} {ωY : IY → RWalk hD RW} {ωZ : IZ → RWalk hD RW}
    (KY : IY → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat))
    (KZ : IZ → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat)) :
    IY ⊕ pbJP ωY ωZ → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat) :=
  Sum.elim (fun κ Φ => KY κ Φ) (fun w Φ => (KY w.1.1 Φ).comp (w.1.2.foldr
    (fun t T => (-((KZ t.1.1 Φ).comp (KY t.1.2 Φ))).comp T) (ContinuousLinearMap.id ℂ (SequenceIndex.LBond S → Mat))))

variable [NeZero N] {G : GaugeGroup N}

section Transfer

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

omit [NeZero N] in
/-- **A family whose terms depend on `𝐔` only** is a family on `𝔔` if `(𝐔, 0, 0, 0) ∈ 𝔔_Y(□, r)` whenever the quadruple
lies in `𝔔(□, r)` (the remark after `def:walk-expansion`). -/
theorem IsWalkFamily.of_reset {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔Y B p δ ω b K)
    (hK : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ.reset ∈ 𝔔Y q r) (h0 : (0 : Mat) ∈ G.lieC) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K := by
  have hadm : ∀ {X} {Φ : Quad S N}, Admissible hD RW 𝔔 X Φ → Admissible hD RW 𝔔Y X Φ.reset :=
    fun hΦ q r hq hr hX => h𝔔 q r _ (hΦ q r hq hr hX)
  have hKr : ∀ ι (Φ : Quad S N), K ι Φ = K ι Φ.reset := fun ι Φ => hK ι Φ Φ.reset rfl
  refine ⟨h.b_nonneg, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hEq => ?_, ?_, ?_, h.majorant⟩
  · rw [hKr ι Φ]
    exact h.reads_last ι Φ.reset (hadm hΦ) f
  · rw [hKr ι Φ]
    exact h.vanishes_first ι Φ.reset (hadm hΦ) f y hy
  · rw [hKr ι Φ]
    exact h.bound ι Φ.reset (hadm hΦ) f y hy
  · rw [hKr ι Φ, hKr ι Φ']
    exact h.local_quad ι _ _ ⟨fun x _ => rfl, fun μ x hx hx' => ⟨(hEq.2.1 μ x hx hx').1, rfl⟩,
      fun μ ν x _ _ _ _ => rfl⟩
  · intro ι U v W _ _ φ hv hΦ
    let φ' : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
      (ContinuousLinearMap.inl ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp φ)
    have heq : ∀ w, (Quad.move U (v + φ w)).reset = Quad.move U ((v.1, 0, 0, 0) + φ' w) := by
      intro w
      rw [Quad.reset_move]
      congr 1
      simp [φ']
    have hv' : ∀ w, LieCQuad G ((v.1, 0, 0, 0) + φ' w) := by
      intro w
      refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
      · simpa [φ'] using (hv w).1 μ x
      · simpa [φ'] using h0
      · simpa [φ'] using h0
      · simpa [φ'] using h0
    have hΦ' : Admissible hD RW 𝔔Y (ω ι).X (Quad.move U (v.1, 0, 0, 0)) := by
      rw [← Quad.reset_move]
      exact hadm hΦ
    have e : (fun w => K ι (Quad.move U (v + φ w))) = fun w => K ι (Quad.move U ((v.1, 0, 0, 0) + φ' w)) :=
      funext fun w => by rw [hKr, heq]
    rw [e]
    exact h.holo ι U (v.1, 0, 0, 0) φ' hv' hΦ'
  · intro ι Φ u hu hΦ hΦu f
    rw [hKr ι (Φ.gauge u), hKr ι Φ, Quad.reset_gauge]
    exact h.covariant ι Φ.reset u hu (hadm hΦ) (by rw [← Quad.reset_gauge]; exact hadm hΦu) f

end Transfer

open Classical in
variable (G hD RW) in
/-- **`lem:perturbed-block-inverse`** (core l. 10355), repaired (see the module documentation): the family of `Y⁻¹`
(on `𝔔_Y`, `(C_inv, -2, θ_Γ/8)`, terms depending on `𝐔` only), a family `(𝒵_ι)` on `𝔔` with `(θ_Z, 2, δ')`, `𝒲 = -𝒵Y⁻¹`;
the terms `𝒴⁻¹_κ` together with `𝒴⁻¹_κ𝒲_{κ₁}⋯𝒲_{κₙ}`, `n ≥ 1`, consecutive indices linked, form a family on `𝔔` with
`(C_inv(1 + c₁(¼, δ_D/4)), -2, δ_D/8)`; where `Y⁻¹` is a two-sided inverse of `Y` and the families expand `Y⁻¹` and `𝒵`,
`Y + 𝒵` has a two-sided inverse of which the family is an expansion. -/
def PerturbedBlockInverseStatementT : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := SequenceIndex.LBond S → Mat
  ∀ (𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)),
    (∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r) →
  ∀ (Cinv θΓ θZ δ' : ℝ), 0 ≤ Cinv → 0 < θΓ → 0 < δ' →
  let δD := min (θΓ / 8) δ'
  (∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δD / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δD / 2 ^ k) ≤ RM ∧
    8 * Real.log S.L ≤ δD / 2 ^ k * RM) →
  let θZY := (S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ
  (S.toContSeq).c1 (1 / 2) (δD / 4) * countN2 S.L RW * θZY ≤ 1 / 2 →
  ∀ {IY IZ : Type} (ωY : IY → RWalk hD RW) (bY : IY → ℝ) (KY : IY → Quad S N → E →L[ℂ] E)
    (ωZ : IZ → RWalk hD RW) (bZ : IZ → ℝ) (KZ : IZ → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY →
    (∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ') →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 δ' ωZ bZ KZ →
  let JW := {t : IZ × IY // (ωZ t.1).Linked (ωY t.2)}
  let KW := fun (t : JW) (Φ : Quad S N) => -((KZ t.1.1 Φ).comp (KY t.1.2 Φ))
  let JP := {w : IY × List JW // w.2 ≠ [] ∧ (w.2.head?.elim True fun t => (ωY w.1).Linked (ωZ t.1.1)) ∧
    w.2.IsChain fun t t' => (ωY t.1.2).Linked (ωZ t'.1.1)}
  let Kfam : IY ⊕ JP → Quad S N → E →L[ℂ] E := Sum.elim (fun κ Φ => KY κ Φ)
    (fun w Φ => (KY w.1.1 Φ).comp (w.1.2.foldr (fun t T => (KW t Φ).comp T) (ContinuousLinearMap.id ℂ E)))
  (∃ b' : IY ⊕ JP → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8) (Sum.elim ωY (pbJPW ωY ωZ)) b' Kfam) ∧
    ∀ (Φ : Quad S N) (Yop Yinv Zop : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ →
      Yop.comp Yinv = ContinuousLinearMap.id ℂ E → Yinv.comp Yop = ContinuousLinearMap.id ℂ E →
      IsWalkExpansion KY Φ Yinv → IsWalkExpansion KZ Φ Zop →
      ∃ Inv : E →L[ℂ] E, (Yop + Zop).comp Inv = ContinuousLinearMap.id ℂ E ∧
        Inv.comp (Yop + Zop) = ContinuousLinearMap.id ℂ E ∧ IsWalkExpansion Kfam Φ Inv

section Neg

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

/-- **The negatives of the terms of a family** form a family with the same constants, for a kind of outputs with a block
norm and an additive action. -/
theorem IsWalkFamily.neg_of_blockNorm {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (hκ₂ : κ₂.IsBlockNorm) (hact : ∀ u (g : E₂), κ₂.act u (-g) = -κ₂.act u g)
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b (fun ι Φ => -K ι Φ) := by
  have hblk : ∀ U (g : E₂) y, κ₂.blk U (-g) y = κ₂.blk U g y := fun U g y => by
    rw [← neg_one_smul ℂ g, hκ₂.smul]
    simp
  refine ⟨h.b_nonneg, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hE => by rw [h.local_quad ι Φ Φ' hE], fun ι U v W _ _ φ hv hΦ => (h.holo ι U v φ hv hΦ).neg,
    fun ι Φ u hu hΦ hΦu f => ?_, h.majorant⟩
  · simp only [ContinuousLinearMap.neg_apply]
    rw [h.reads_last ι Φ hΦ f]
  · simp only [ContinuousLinearMap.neg_apply]
    rw [hblk]
    exact h.vanishes_first ι Φ hΦ f y hy
  · simp only [ContinuousLinearMap.neg_apply]
    rw [hblk]
    exact h.bound ι Φ hΦ f y hy
  · simp only [ContinuousLinearMap.neg_apply]
    rw [h.covariant ι Φ u hu hΦ hΦu f, hact]

end Neg

omit [NeZero N] in
lemma dataKind_act_neg (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : SequenceIndex.LBond S → Mat) : (dataKind S).act u (-g) = -(dataKind S).act u g := by
  funext c
  simp [dataKind, Ad]

omit [NeZero N] in
lemma dataKind_hRM (hR : 12 * S.L ≤ S.R) : S.L ≤ S.R * S.L ^ S.mM :=
  le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))

/-- `N''θ_{ZY} ≤ ½`, from `c₁(½, δ_D/4)N''θ_{ZY} ≤ ½` and `c₁ ≥ 1`. -/
lemma pb_small {c x : ℝ} (hc : 1 ≤ c) (h : c * x ≤ 1 / 2) : x ≤ 1 / 2 := by
  rcases le_total 0 x with hx | hx
  · calc x = 1 * x := (one_mul x).symm
      _ ≤ c * x := mul_le_mul_of_nonneg_right hc hx
      _ ≤ 1 / 2 := h
  · linarith

/-- The algebra of the inverse: `(Y + 𝒵)⁻¹ = Y⁻¹(1 + 𝒵Y⁻¹)⁻¹`, two-sided. -/
lemma pb_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Yop Yinv Zop Inv' : E →L[ℂ] E}
    (hYY1 : Yop * Yinv = 1) (hYY2 : Yinv * Yop = 1) (h1 : (1 - -(Zop * Yinv)) * Inv' = 1)
    (h2 : Inv' * (1 - -(Zop * Yinv)) = 1) :
    (Yop + Zop) * (Yinv * Inv') = 1 ∧ (Yinv * Inv') * (Yop + Zop) = 1 := by
  rw [sub_neg_eq_add] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, add_mul, hYY1]
    exact h1
  · have hYZ : Yop + Zop = (1 + Zop * Yinv) * Yop := by rw [add_mul, one_mul, mul_assoc, hYY2, mul_one]
    rw [hYZ, mul_assoc, ← mul_assoc Inv', h2, one_mul, hYY2]

/-- **`lem:perturbed-block-inverse`** (core l. 10355), repaired. -/
theorem perturbed_block_inverse_T : PerturbedBlockInverseStatementT hD RW G := by
  intro h28 hsep RM E 𝔔 𝔔Y h𝔔 Cinv θΓ θZ δ' hCinv hθΓ hδ' δD hpar θZY hsmall IY IZ ωY bY KY ωZ bZ KZ hY hYU hZ
    JW KW JP Kfam
  have dk := dataKind_isBlockNorm (N := N) S (dataKind_hRM hR)
  have hδD : 0 < δD := lt_min (by positivity) hδ'
  have hRM0 : (0 : ℝ) ≤ RM := by show (0 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ); positivity
  obtain ⟨Pi, Pii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- the family of `Y⁻¹` on `𝔔`
  have hYq := hY.of_reset hYU (fun q r Φ hΦ => h𝔔 q r Φ hΦ) (GaugeGroup.lie_subset_lieC G.zero_mem_lie)
  have hY1 := hYq.mono_rate dk.nonneg (min_le_left _ _ : δD ≤ θΓ / 8)
  have hZ1 := hZ.mono_rate dk.nonneg (min_le_right _ _ : δD ≤ δ')
  -- the products `𝒵_ιY⁻¹_κ`
  have hr0 : (S.toContSeq).r1 (1 / 4) δD ≤ RM := by
    have := (hpar 0 (by norm_num)).1
    rwa [pow_zero, div_one] at this
  obtain ⟨-, ωW, hcW, hfW, hxW⟩ := Pi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔 θZ Cinv 2 (-2) δD
    ωZ bZ KZ ωY bY KY hZ1 hY1 hδD hr0 (by
      have := (hpar 0 (by norm_num)).2.2
      rw [pow_zero, div_one] at this
      rw [show |((-2 : ℤ) : ℝ)| = 2 by norm_num]
      linarith)
  have hfW' := (hfW.neg_of_blockNorm dk dataKind_act_neg).congr_params (B' := θZY)
    (by simp only [θZY, Int.reduceNeg, Int.reduceAbs, Int.natAbs_neg]; norm_num; ring)
    (show (2 : ℤ) + -2 = 0 by norm_num) rfl
  -- the series of `(𝒲_κ)`
  obtain ⟨ω₃, hc3, hf3, hx3⟩ := Pii (dataKind S) dk 𝔔 θZY (δD / 2) ωW _ KW hfW' (by positivity)
    (by
      have := (hpar 2 (by norm_num)).2.1
      rwa [show δD / 2 / 2 = δD / 2 ^ 2 by ring])
    (by rw [show δD / 2 / 2 = δD / 4 by ring]; exact hsmall)
  -- the products `Y⁻¹_κ𝒲_{κ₁}⋯𝒲_{κₙ}`
  have hY4 := hY1.mono_rate dk.nonneg (show δD / 4 ≤ δD by linarith)
  obtain ⟨-, ωP, hcP, hfP, hxP⟩ := Pi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔 Cinv (2 * θZY) (-2) 0
    (δD / 4) ωY bY KY ω₃ _ _ hY4 (hf3.congr_params rfl rfl (by ring)) (by positivity)
    (by
      have := (hpar 2 (by norm_num)).1
      rwa [show δD / 2 ^ 2 = δD / 4 by norm_num] at this)
    (by simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity)
  -- the indices
  have hWL : ∀ t t' : JW, (ωW t).Linked (ωW t') ↔ (ωY t.1.2).Linked (ωZ t'.1.1) := fun t t' =>
    RWalk.linked_congr (RWalk.last_of_append (hcW t)) (RWalk.first_of_append (hcW t'))
  have hchain : ∀ l : List JW, l.IsChain (fun t t' => (ωW t).Linked (ωW t')) ↔
      l.IsChain (fun t t' => (ωY t.1.2).Linked (ωZ t'.1.1)) := fun l =>
    ⟨fun h => h.imp fun t t' => (hWL t t').1, fun h => h.imp fun t t' => (hWL t t').2⟩
  have hhead : ∀ (l : List JW) (hl : l ≠ []) (hl' : l ≠ [] ∧ l.IsChain fun t t' => (ωW t).Linked (ωW t')) (κ : IY),
      (ωY κ).Linked (ω₃ ⟨l, hl'⟩) ↔ (l.head?.elim True fun t => (ωY κ).Linked (ωZ t.1.1)) := by
    intro l hl hl' κ
    rw [List.head?_eq_some_head hl]
    show _ ↔ (ωY κ).Linked (ωZ (l.head hl).1.1)
    refine RWalk.linked_congr rfl ?_
    rw [RWalk.first_of_flatten ωW hl (hc3 ⟨l, hl'⟩)]
    exact RWalk.first_of_append (hcW _)
  let e : JP ≃ {q : IY × {l : List JW // l ≠ [] ∧ l.IsChain fun t t' => (ωW t).Linked (ωW t')} //
      (ωY q.1).Linked (ω₃ q.2)} :=
    { toFun := fun w => ⟨(w.1.1, ⟨w.1.2, w.2.1, (hchain _).2 w.2.2.2⟩),
        (hhead w.1.2 w.2.1 ⟨w.2.1, (hchain _).2 w.2.2.2⟩ w.1.1).2 w.2.2.1⟩
      invFun := fun q => ⟨(q.1.1, q.1.2.1), q.1.2.2.1, (hhead q.1.2.1 q.1.2.2.1 q.1.2.2 q.1.1).1 q.2,
        (hchain _).1 q.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- the constant
  have hc1h : 1 ≤ (S.toContSeq).c1 (1 / 2) (δD / 4) := c1_ge_one' S (by norm_num) (by positivity)
  have hc1q : 1 ≤ (S.toContSeq).c1 (1 / 4) (δD / 4) := c1_ge_one' S (by norm_num) (by positivity)
  have hN : countN2 S.L RW * θZY ≤ 1 / 2 := pb_small hc1h (by rw [← mul_assoc]; exact hsmall)
  have hconst : Cinv + (S.toContSeq).c1 (1 / 4) (δD / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * Cinv *
      (2 * θZY) ≤ Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4)) := by
    have h2 : (S.toContSeq).c1 (1 / 4) (δD / 4) * Cinv * (2 * (countN2 S.L RW * θZY)) ≤
        (S.toContSeq).c1 (1 / 4) (δD / 4) * Cinv * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hCinv)
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    nlinarith
  have hY8 := hY1.mono_rate dk.nonneg (show δD / 8 ≤ δD by linarith)
  have hfPe := (hfP.equiv e).congr_params rfl (show (-2 : ℤ) + 0 = -2 by norm_num)
    (show δD / 4 / 2 = δD / 8 by ring)
  have hfam := (hY8.sum hfPe).mono_const hconst
  refine ⟨⟨_, hfam.congr_walks' (ω' := Sum.elim ωY (pbJPW ωY ωZ)) ?_⟩, ?_⟩
  · rintro (κ | w)
    · rfl
    · show (ωP (e w)).cubes = (pbJPW ωY ωZ w).cubes
      rw [hcP, hc3, pbJPW_cubes]
      show (ωY w.1.1).cubes ++ _ = _
      congr 2
      exact List.map_congr_left fun t _ => hcW t
  · intro Φ Yop Yinv Zop hΦ hYY1 hYY2 hYx hZx
    have hWx : IsWalkExpansion KW Φ (-(Zop.comp Yinv)) := fun f => by
      have := (hxW Φ Zop Yinv hΦ hZx hYx f).neg
      simpa only [KW, ContinuousLinearMap.neg_apply] using this
    obtain ⟨Inv', h1, h2, hprod⟩ := hx3 Φ _ hΦ hWx
    have hPx := (hxP Φ Yinv _ hΦ hYx hprod).equiv e
    obtain ⟨i1, i2⟩ := pb_inverse (Yop := Yop) (Yinv := Yinv) (Zop := Zop) (Inv' := Inv') hYY1 hYY2 h1 h2
    refine ⟨Yinv.comp Inv', i1, i2, ?_⟩
    have hsum := hYx.sum hPx
    have heq : Yinv + Yinv.comp (Inv' - ContinuousLinearMap.id ℂ E) = Yinv.comp Inv' := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      abel
    rw [heq] at hsum
    exact hsum

end WalkFamilies
end CoreLean

end
