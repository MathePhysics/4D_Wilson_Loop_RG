import CoreLean.ParametrixI

/-! # `lem:parametrix-walks`(ii): the products `h̄_□Γ_□h̄_□Θ_{κ₁}⋯Θ_{κₙ}`

BALABAN_CORE.tex, l. 9861, 9874. From two families, `C_□ = h̄_□Γ_□h̄_□` with `(C_Γ, -q, θ)` and `(Θ_κ)` with
`(θ_Θ, 0, θ/2)`: `walk_expansion_product`(ii) (`chain_family`) gives the chains `Θ_{κ₁}⋯Θ_{κₙ}` with
`(2θ_Θ, 0, θ/4)`, `lem:walk-expansion-product`(i) (`prod_family`, `p' = 0`, rate `θ/4`) their products with `C_□` with
`(2c₁(¼, θ/4)N''C_Γθ_Θ, -q, θ/8)`, and the union with `(C_□)` (lists `[]`) the family of (ii) with
`(C_Γ(1 + c₁(¼, θ/4)), -q, θ/8)`, since `N''θ_Θ ≤ ½`. General tools: `IsWalkFamily.mono_rate`, `mono_const`,
`sumElim`, `equiv`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section General

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B B' : ℝ} {p : ℤ} {δ : ℝ} {I J : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → E₁ →L[ℂ] E₂}

lemma RWalk.ext' {ω ω' : RWalk hD RW} (h : ω.cubes = ω'.cubes) : ω = ω' := by
  cases ω
  cases ω'
  subst h
  rfl

open Classical in
/-- A family with the rate `δ` is a family with every smaller rate. -/
lemma IsWalkFamily.mono_rate (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y)
    {δ' : ℝ} (hδ' : δ' ≤ δ) : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ' ω b K := by
  refine ⟨h.b_nonneg, h.reads_last, h.vanishes_first, fun ι Φ hΦ f y hy => ?_, h.local_quad, h.holo,
    h.covariant, h.majorant⟩
  refine (h.bound ι Φ hΦ f y hy).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ'
      ((ω ι).dist_nonneg _ _)))) (hκ₁ _ _ _)) (mul_nonneg (h.b_nonneg ι)
        (zpow_nonneg (vectorBlockSpacing_pos S y.1).le p)))

/-- A family with the constant `B` is a family with every larger constant. -/
lemma IsWalkFamily.mono_const (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hB : B ≤ B') :
    IsWalkFamily G κ₁ κ₂ 𝔔 B' p δ ω b K :=
  ⟨h.b_nonneg, h.reads_last, h.vanishes_first, h.bound, h.local_quad, h.holo, h.covariant,
    fun q r s hs => (h.majorant q r s hs).trans hB⟩

/-- **The union of two families** with the same exponent and rate, with the sum of the constants. -/
lemma IsWalkFamily.sumElim {ω' : J → RWalk hD RW} {b' : J → ℝ} {K' : J → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (h' : IsWalkFamily G κ₁ κ₂ 𝔔 B' p δ ω' b' K') :
    IsWalkFamily G κ₁ κ₂ 𝔔 (B + B') p δ (Sum.elim ω ω') (Sum.elim b b') (Sum.elim K K') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q r s hs => ?_⟩
  · rintro (i | j)
    exacts [h.b_nonneg i, h'.b_nonneg j]
  · rintro (i | j)
    exacts [h.reads_last i, h'.reads_last j]
  · rintro (i | j)
    exacts [h.vanishes_first i, h'.vanishes_first j]
  · rintro (i | j)
    exacts [h.bound i, h'.bound j]
  · rintro (i | j)
    exacts [h.local_quad i, h'.local_quad j]
  · rintro (i | j)
    exacts [h.holo i, h'.holo j]
  · rintro (i | j)
    exacts [h.covariant i, h'.covariant j]
  · rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.sum_disjSum]
    exact add_le_add (h.majorant q r _ fun i hi => hs _ (Finset.mem_toLeft.mp hi))
      (h'.majorant q r _ fun j hj => hs _ (Finset.mem_toRight.mp hj))

/-- **A family transported along an equivalence of the index sets.** -/
lemma IsWalkFamily.equiv {J' : Type*} (e : J' ≃ I) (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ (fun x => ω (e x)) (fun x => b (e x)) (fun x => K (e x)) := by
  refine ⟨fun x => h.b_nonneg _, fun x => h.reads_last _, fun x => h.vanishes_first _, fun x => h.bound _,
    fun x => h.local_quad _, fun x => h.holo _, fun x => h.covariant _, fun q r s hs => ?_⟩
  have h2 := h.majorant q r (s.map e.toEmbedding) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hs x hx
  rw [Finset.sum_map] at h2
  exact h2

end General

section Chains2

variable {D K : Type} (ω₁ : D → RWalk hD RW) (ωΘ : K → RWalk hD RW)

/-- **The index set of (ii)**: a cube `□` and a chain `κ₁ ⋯ κₙ`, `n ≥ 0`, of linked error terms, the first linked to
`ω₁(□)`. -/
abbrev ParIdx := {w : D × List K // (w.2.head?.elim True fun k => (ω₁ w.1).Linked (ωΘ k)) ∧
  w.2.IsChain fun k k' => (ωΘ k).Linked (ωΘ k')}

/-- The pairs of a cube and a nonempty chain linked to it. -/
abbrev ParProdIdx := {x : D × Chains ωΘ // (ω₁ x.1).Linked (chainRW ωΘ x.2.1 x.2.2.1 x.2.2.2)}

/-- The walk of an index of (ii): `ω₁(□)` followed by the walks of the chain. -/
def parWalk (w : ParIdx ω₁ ωΘ) : RWalk hD RW where
  cubes := (ω₁ w.1.1).cubes ++ (w.1.2.map fun k => (ωΘ k).cubes).flatten
  ne := by simp [(ω₁ w.1.1).ne]
  mem := fun c hc => by
    rcases List.mem_append.mp hc with h | h
    · exact (ω₁ w.1.1).mem c h
    · obtain ⟨cs, hcs, hc'⟩ := List.mem_flatten.mp h
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hcs
      exact (ωΘ k).mem c hc'
  chain := by
    refine List.IsChain.append (ω₁ w.1.1).chain (flatten_chain ωΘ w.1.2 w.2.2) ?_
    intro a ha c hc
    obtain ⟨⟨d, l⟩, hl, hch⟩ := w
    cases l with
    | nil => simp at hc
    | cons k l =>
      have ha' : a = (ω₁ d).last := by
        rw [List.getLast?_eq_getLast (ω₁ d).ne] at ha
        exact (Option.some_inj.1 ha).symm
      have hc' : c = (ωΘ k).first := by
        rw [List.map_cons, List.flatten_cons, List.head?_append, List.head?_eq_head (ωΘ k).ne] at hc
        exact (Option.some_inj.1 hc).symm
      subst ha' hc'
      exact linked_junction hl

/-- The map from the cubes and the linked pairs to the indices of (ii). -/
def parSplit : D ⊕ ParProdIdx ω₁ ωΘ → ParIdx ω₁ ωΘ
  | Sum.inl d => ⟨(d, []), trivial, List.isChain_nil⟩
  | Sum.inr x => ⟨(x.1.1, x.1.2.1), by
      obtain ⟨⟨d, ⟨l, hne, hch⟩⟩, hl⟩ := x
      obtain ⟨k, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact (linked_chainRW_iff (ω₁ d) (k :: l') hne hch).mp hl, x.1.2.2.2⟩

lemma parSplit_bijective : Function.Bijective (parSplit ω₁ ωΘ) := by
  constructor
  · rintro (d | x) (d' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [parSplit, Prod.mk.injEq] at h'
    · rw [h'.1]
    · exact absurd h'.2.symm x'.1.2.2.1
    · exact absurd h'.2 x.1.2.2.1
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext h'.1 (Subtype.ext h'.2)))
  · rintro ⟨⟨d, l⟩, hl, hch⟩
    cases l with
    | nil => exact ⟨Sum.inl d, rfl⟩
    | cons k l' =>
      refine ⟨Sum.inr ⟨(d, ⟨k :: l', List.cons_ne_nil _ _, hch⟩), ?_⟩, rfl⟩
      exact (linked_chainRW_iff (ω₁ d) (k :: l') (List.cons_ne_nil _ _) hch).mpr hl

lemma parWalk_inl (d : D) : parWalk ω₁ ωΘ (parSplit ω₁ ωΘ (Sum.inl d)) = ω₁ d :=
  RWalk.ext' (by simp [parWalk, parSplit])

lemma parWalk_inr (x : ParProdIdx ω₁ ωΘ) : parWalk ω₁ ωΘ (parSplit ω₁ ωΘ (Sum.inr x)) = RWalk.compose x.2 :=
  RWalk.ext' rfl

end Chains2

/-- `c₁(α, δ) ≥ 1` for `0 < αδ ≤ 1`. -/
lemma c1_ge_one (S : SeqDom) {α δ : ℝ} (h0 : 0 < α * δ) (h1 : α * δ ≤ 1) : 1 ≤ (S.toContSeq).c1 α δ := by
  have hL : (1 : ℝ) ≤ ((S.toContSeq).L : ℝ) := by exact_mod_cast (S.toContSeq).L_pos
  unfold Summation.ContSeq.c1
  have a1 : (1 : ℝ) ≤ 2 ^ 21 := by norm_num
  have a2 : (1 : ℝ) ≤ ((S.toContSeq).L : ℝ) ^ 8 := one_le_pow₀ hL
  have a3 : (1 : ℝ) ≤ Real.exp (2 * (α * δ)) := Real.one_le_exp (by positivity)
  have a4 : (1 : ℝ) ≤ (α * δ)⁻¹ ^ 4 := one_le_pow₀ ((one_le_inv₀ h0).mpr h1)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a1 a2) a3) a4

section FamilyII

variable {G : GaugeGroup N}

open Classical in
/-- **`lem:parametrix-walks`(ii)** from the two families `(C_□)` with `(C_Γ, -q, θ)` and `(Θ_κ)` with `(θ_Θ, 0, θ/2)`. -/
theorem parametrix_ii_core (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (q : ℤ) (θ CΓ θΘ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hCΓ : 0 < CΓ) (hθΘ : 0 ≤ θΘ)
    {D K : Type} (ω₁ : D → RWalk hD RW) (b₁ : D → ℝ) (ωΘ : K → RWalk hD RW) (bΘ : K → ℝ)
    (hr1 : (S.toContSeq).r1 (1 / 4) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (θ / 4) * countN2 S.L RW * θΘ ≤ 1 / 2) :
    ∃ bP : ParIdx ω₁ ωΘ → ℝ, ∀ C : D → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₁ C →
      ∀ Θ : K → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θΘ 0 (θ / 2) ωΘ bΘ Θ →
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        (CΓ * (1 + (S.toContSeq).c1 (1 / 4) (θ / 4))) (-q) (θ / 8) (parWalk ω₁ ωΘ) bP
        (fun w Φ => (C w.1.1 Φ).comp (w.1.2.foldr (fun k T => (Θ k Φ).comp T) (ContinuousLinearMap.id ℂ _))) := by
  -- the index equivalence and the walks do not depend on the operators
  obtain ⟨e, he⟩ : ∃ e : D ⊕ ParProdIdx ω₁ ωΘ ≃ ParIdx ω₁ ωΘ, ⇑e = parSplit ω₁ ωΘ :=
    ⟨Equiv.ofBijective _ (parSplit_bijective ω₁ ωΘ), rfl⟩
  have hω : (fun w => Sum.elim ω₁ (fun x : ParProdIdx ω₁ ωΘ => RWalk.compose x.2) (e.symm w)) = parWalk ω₁ ωΘ := by
    funext w
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [e.symm_apply_apply, he]
    rcases x with d | x
    · exact (parWalk_inl ω₁ ωΘ d).symm
    · exact (parWalk_inr ω₁ ωΘ x).symm
  refine ⟨fun w => Sum.elim b₁ (fun x : ParProdIdx ω₁ ωΘ => (S.toContSeq).c1 (1 / 4) (θ / 4) *
    (S.L : ℝ) ^ (0 : ℤ).natAbs * b₁ x.1.1 * ((S.toContSeq).c1 (1 / 2) (θ / 4) ^ (x.1.2.1.length - 1) *
      (x.1.2.1.map bΘ).prod)) (e.symm w), fun C hF1 Θ hΘ => ?_⟩
  have hRM := L_le_RM (S := S) hR
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  have hnn : ∀ U f y, 0 ≤ (dataKind (N := N) S).blk U f y := dataKind_blk_nonneg S
  have e4 : θ / 2 / 2 = θ / 4 := by ring
  -- the chains `Θ_{κ₁}⋯Θ_{κₙ}`: `(2θ_Θ, 0, θ/4)`
  have hch := chain_family hΘ hκ (half_pos hθ) (by rw [e4]; exact hr2) hsep (by rw [e4]; exact hsmall)
  rw [e4] at hch
  -- their products with `C_□`: `(c₁(¼, θ/4)N''C_Γ · 2θ_Θ, -q, θ/8)`
  have hp0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ θ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hprod := prod_family hsep (hF1.mono_rate hnn (show θ / 4 ≤ θ by linarith)) hch hκ hκ (by positivity) hr1 hp0
  rw [show θ / 4 / 2 = θ / 8 by ring, add_zero] at hprod
  -- the union with `(C_□)`, transported to the indices of (ii)
  have hsum := (hF1.mono_rate hnn (show θ / 8 ≤ θ by linarith)).sumElim hprod
  have heq := hsum.equiv e.symm
  have hK : (fun w => Sum.elim C (fun (x : ParProdIdx ω₁ ωΘ) Φ => (C x.1.1 Φ).comp (chainProd Θ x.1.2.1 Φ))
      (e.symm w)) = fun (w : ParIdx ω₁ ωΘ) Φ => (C w.1.1 Φ).comp
        (w.1.2.foldr (fun k T => (Θ k Φ).comp T) (ContinuousLinearMap.id ℂ _)) := by
    funext w Φ
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [e.symm_apply_apply, he]
    rcases x with d | x
    · show C d Φ = (C d Φ).comp (ContinuousLinearMap.id ℂ _)
      rw [ContinuousLinearMap.comp_id]
    · rfl
  -- the constant: `N''θ_Θ ≤ ½` since `c₁(½, θ/4) ≥ 1`
  have hc1 : 1 ≤ (S.toContSeq).c1 (1 / 2) (θ / 4) := c1_ge_one S (by positivity) (by nlinarith)
  have hN0 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  have hNθ : countN2 S.L RW * θΘ ≤ 1 / 2 := by
    have h := mul_nonneg hN0 hθΘ
    nlinarith
  have hc4 : 0 ≤ (S.toContSeq).c1 (1 / 4) (θ / 4) := c1_nonneg _ _
  have hconst : CΓ + (S.toContSeq).c1 (1 / 4) (θ / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * CΓ *
      (2 * θΘ) ≤ CΓ * (1 + (S.toContSeq).c1 (1 / 4) (θ / 4)) := by
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    have h := mul_le_mul_of_nonneg_left (show 2 * (countN2 S.L RW * θΘ) ≤ 1 by linarith)
      (mul_nonneg hc4 hCΓ.le)
    nlinarith
  rw [← hω, ← hK]
  exact heq.mono_const hconst

end FamilyII

end WalkFamilies
end CoreLean

end
