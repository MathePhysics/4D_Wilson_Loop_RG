module

public import CoreLean.WilsonLoop.Proof.ArcGroupTensor
public import CoreLean.WilsonLoop.Proof.GroupTensorMembers

/-!
# The tensor of a block with touched members

## Main result

`IsArcFamily.norm_groupTensor_le_prod_members` gives [WL] `eq:tensor-members` for the
block of the word expansion, given analyticity along the scaled moves and bounds on the
single factors. The domain of the moved pairs is a separate step.

## Implementation notes

We scale on each component of the cubes of the block. Locality makes a parameter
irrelevant when the corresponding scaled field vanishes. The two projective products
cost at most the product of the transport norms times the insertion norms, with
one insertion per member regardless of the number of its intervals.

## References

[WL] `lem:word-expansion`, `lem:tensor-members`, `eq:member-radius`.
-/

@[expose] public section

noncomputable section

open Finset Function PiTensorProduct
open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open ParamExp CyclicArc

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N}

section Locality

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {Γ : SimpleGraph ι} {σ : Finset ι}
  {Δ : Fin 4 → Site n → ι} {Δ' : Fin 4 → Site m → ι}

/-- If the field vanishes on one component then its parameters have no effect
([WL] `lem:tensor-members`, the vanishing before Schwarz). -/
theorem LocalisationField.IsLocal.toFun_update_eq_of_zero {H : LocalisationField G n m ι}
    (hH : H.IsLocal Γ Δ Δ') {B : Form1 N m} (hB : ‖B‖ < H.fieldRadius)
    {C : Finset ι} (hC : C ∈ (Γ.componentsIn σ).parts)
    (hz : ∀ μ y, Δ' μ y ∈ C → B μ y = 0) {i : ι} (hi : i ∈ C)
    {p : ι → ℂ} (hp : p ∈ unitBox σ 0) :
    H (update p i 1) B = H (update p i 0) B := by
  have hiσ : i ∈ σ := (Γ.componentsIn σ).part_subset i
    (by rw [(Γ.componentsIn σ).part_eq_of_mem hC hi]; exact hi)
  have h₁ : update p i 1 ∈ unitBox σ 0 := by
    simpa using update_ofReal_mem_unitBox hp hiσ (Set.right_mem_Icc.2 zero_le_one)
  have h₀ : update p i 0 ∈ unitBox σ 0 := by
    simpa using update_ofReal_mem_unitBox hp hiσ (Set.left_mem_Icc.2 zero_le_one)
  have hd₁ := LocalisationField.mk_mem_domain_of_mem_unitBox h₁ hB
  have hd₀ := LocalisationField.mk_mem_domain_of_mem_unitBox h₀ hB
  funext μ y
  by_cases hy : Δ μ y ∈ σ
  · by_cases hc : Δ μ y ∈ C
    · have vanishes {s} (hs : s ∈ unitBox σ 0) : H s B μ y = 0 := by
        apply norm_le_zero_iff.mp
        simpa using hH.norm_toFun_le_on (LocalisationField.mk_mem_domain_of_mem_unitBox hs hB)
          hs.2 hC le_rfl (fun ν z h ↦ by rw [hz ν z h, norm_zero]) hc
      rw [vanishes h₁, vanishes h₀]
    · refine hH.toFun_congr hd₁ hd₀ h₁.2 h₀.2 ((Γ.componentsIn σ).part_mem.2 hy) ?_
        (fun _ _ _ ↦ rfl) μ y ((Γ.componentsIn σ).mem_part hy)
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        apply hc
        rw [← (Γ.componentsIn σ).part_eq_of_mem hC hi,
          (Γ.componentsIn σ).part_eq_of_mem ((Γ.componentsIn σ).part_mem.2 hy) hj]
        exact (Γ.componentsIn σ).mem_part hy
      rw [update_of_ne hji, update_of_ne hji]
  · rw [hH.toFun_eq_zero hd₁ h₁.2 hy, hH.toFun_eq_zero hd₀ h₀.2 hy]

omit [DecidableEq ι] in
/-- Analyticity of a single transport along a scaled move ([WL] `lem:tensor-members`). -/
theorem LocalisationField.analyticAt_moveTransportOver {H : LocalisationField G n m ι}
    (hG : G.LieInput) (η : ℂ) (U : GField G n) (a : Form1 N n)
    {κ : Type*} {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) (c : κ) (b : Bond n)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {B : X → Form1 N m}
    {t : X} {p : ι → ℂ} (hW : AnalyticAt ℂ (fun z ↦ H z.2 (B z.1)) (t, p)) :
    AnalyticAt ℂ (fun z ↦ H.moveTransportOver hG η U a (B z.1) π z.2 c b) (t, p) := by
  have hb := (π c).analyticAt_bondTransportC_comp (E := X × (ι → ℂ)) hG U b
    (z := (t, p)) (Bs := [fun z ↦ η • H z.2 (B z.1), fun _ ↦ η • a]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact (analyticAt_const (v := η)).smul hW
      · exact analyticAt_const)
  simpa only [moveTransportOver, List.map_cons, List.map_nil] using hb

end Locality

namespace IsArcFamily

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → List (Bond n)}
  {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  {g : CubeGrid n} {bc : Bond n → Finset g.Idx} {dep : Q → Finset (Site n)}
  {S : Finset g.Idx} (P : (factorGroups (wallGraph (ZMod g.num)) S
    fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts)
  (h : IsArcFamily ints 𝔅)

/-- The member at a nontransport factor of `P` ([WL] `lem:tensor-members`). -/
def groupMember (j : {j : P.1 // ¬j.1.1.isLeft}) : 𝔅 :=
  ⟨j.1.1.1.getRight (by simpa using j.2), by
    have hj := j.1.1.2
    rw [← Sum.inr_getRight j.1.1.1 (by simpa using j.2)] at hj
    exact inr_mem_familyFactors.1 hj⟩

variable {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)]

/-- Product of the factors before differentiation in [WL] `lem:tensor-members`. -/
def blockTensor (u : ∀ c, Bond n → 𝒜 c) (Y : ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :=
  ⨂ₜ[ℂ] j : P.1, h.factorTensor u Y j.1

/-- The word expansion takes the coefficient of the block product ([WL] `lem:word-expansion`). -/
theorem groupTensor_eq_coeff (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    h.groupTensor g bc dep τ u Y S P =
      coeff (groupCubes P) (fun s ↦ h.blockTensor P (u s) (Y s)) 0 := by
  rfl

/-- Analyticity of the product in both sets of variables ([WL] `lem:tensor-members`). -/
theorem analyticAt_blockTensor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {u : X → ∀ c, Bond n → 𝒜 c} {Y : X → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c b, AnalyticAt ℂ (fun z ↦ u z c b) x)
    (hY : ∀ W, AnalyticAt ℂ (fun z ↦ Y z W) x) :
    AnalyticAt ℂ (fun z ↦ h.blockTensor P (u z) (Y z)) x := by
  refine ((tprodL ℂ (E := fun j : P.1 ↦
    ⨂[ℂ] i : familyFactorPlaces ints 𝔅 j.1, 𝒜 i.1.1)).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun j ↦ ?_)
  exact h.analyticAt_factorTensor (u := u) (Y := Y) (fun c i ↦ hu c ((γ c).get i)) hY j.1

omit [∀ c, FiniteDimensional ℂ (𝒜 c)] in
/-- Separate the free bonds and the touched insertions in the product bound
([WL] `lem:tensor-members`). -/
theorem norm_blockTensor_le (u : ∀ c, Bond n → 𝒜 c) (Y : ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1)
    {R : ℝ} (hu : ∀ (x : Σ c, Fin (γ c).length) (hx : .inl x ∈ familyFactors ints 𝔅),
      ⟨.inl x, hx⟩ ∈ P.1 → ‖u x.1 ((γ x.1).get x.2)‖ ≤ Real.exp R) :
    ‖h.blockTensor P u Y‖ ≤ Real.exp (Fintype.card {j : P.1 // j.1.1.isLeft} * R) *
      ∏ j, ‖Y (groupMember P j)‖ := by
  refine (projectiveSeminorm_tprod_le (𝕜 := ℂ) (fun j : P.1 ↦ h.factorTensor u Y j.1)).trans ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : P.1 ↦ j.1.1.isLeft),
    Real.exp_nat_mul, ← card_univ, ← prod_const]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_) (le_of_eq ?_)
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · intro j _
    rw [h.factorTensor_of_isLeft u Y j.2]
    refine (projectiveSeminorm_tprod_le _).trans ?_
    refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (g := fun _ ↦ Real.exp R) ?_).trans_eq ?_
    · rintro ⟨i, hi⟩ _
      rw [← Sum.inl_getLeft _ j.2] at hi
      have he : Sum.inl (headPlace (𝔅.biUnion ints) i) = j.1.1.1 :=
        (congrArg Sum.inl (mem_familyFactorPlaces_inl.1 hi)).trans (Sum.inl_getLeft _ j.2)
      have hx : .inl (headPlace (𝔅.biUnion ints) i) ∈ familyFactors ints 𝔅 := he.symm ▸ j.1.1.2
      have hj : (⟨_, hx⟩ : familyFactors ints 𝔅) = j.1.1 := Subtype.ext he
      exact hu _ hx (hj.symm ▸ j.1.2)
    · rw [prod_const, card_univ, card_familyFactorPlaces_of_isLeft j.2, pow_one]
  · refine prod_congr rfl fun j _ ↦ ?_
    have he : (⟨.inr (groupMember P j).1, inr_mem_familyFactors.2 (groupMember P j).2⟩ :
        familyFactors ints 𝔅) = j.1.1 :=
      Subtype.ext (Sum.inr_getRight _ (by simpa using j.2))
    rw [← he]
    exact h.norm_factorTensor_inr u Y (groupMember P j).2

/-- The components over which [WL] `eq:tensor-members` takes the product. -/
abbrev GroupComponent := ↥((wallGraph (ZMod g.num)).componentsIn (groupCubes P)).parts

/-- Joint domain in [WL] `lem:tensor-members`. Component scalars range over their
closed discs, while the localisation parameters range over the open polydisc. -/
def memberDomain (x : GroupComponent P → ℝ) (ρ k : ℝ) :
    Set ((GroupComponent P → ℂ) × (g.Idx → ℂ)) :=
  tensorDisc x ρ ×ˢ openPolydisc (groupCubes P) (Real.exp k)

/-- **[WL] `eq:tensor-members` for the block of the word expansion.** Take
`B t = B' + ∑ C, (t C - 1) • 1_C B'` and `x C = |B'|_C`. Disjointness gives
`1_C (B t) = t C • 1_C B'`, hence `hscale`. Outside the components the field is
unchanged, so `B 1 = B'` on the whole lattice.

Take `ρ = min ε_H r_α` and `A = 4 Λ̄ M c'_π ‖a'‖_∞`. The single-bond bound `exp R`
and its budget are the inputs from `norm_bondTransportC_le`,
`groupArcLength_le` and `eq:epsilon-h`. The insertions `I` read the move over the
background, including its current. Take `M` to be their individual norm suprema.

Analyticity of the move and of each insertion along it on the component discs
and the open parameter polydisc is required explicitly. Membership of the moved pairs
in the domains of the step remains separate.
The disc includes `t = 1` and agrees with the source when `x Y ≤ ρ` by `mem_tensorDisc_iff`. -/
theorem norm_groupTensor_le_prod_members {d : κ → ℕ} {H : LocalisationField G n m g.Idx}
    {Δ : Fin 4 → Site n → g.Idx} {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hG : G.LieInput) (η : ℂ)
    (U : GField G n) (a : Form1 N n) (π : ∀ c, UnitaryRep G (d c))
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (B : (GroupComponent P → ℂ) → Form1 N m)
    (I : Form1 N n → ∀ W : 𝔅, ⨂[ℂ] i : ints W, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    {k ρ A R : ℝ} (hk : 1 ≤ k) (hρ : 0 < ρ) {x : GroupComponent P → ℝ}
    (hscale : ∀ t C, ‖cubeIndicator Δ' (C.1 : Set g.Idx) (B t)‖ = ‖t C‖ * x C)
    (hB : ∀ t ∈ tensorDisc x ρ, ‖B t‖ < H.fieldRadius)
    (hW : ∀ z ∈ memberDomain P x ρ k, AnalyticAt ℂ (fun w ↦ H w.2 (B w.1)) z)
    (hI : ∀ z ∈ memberDomain P x ρ k, ∀ W, AnalyticAt ℂ (fun w ↦ I (H w.2 (B w.1)) W) z)
    (hu : ∀ z ∈ memberDomain P x ρ k,
      ∀ (i : Σ c, Fin (γ c).length) (hi : .inl i ∈ familyFactors ints 𝔅), ⟨.inl i, hi⟩ ∈ P.1 →
        ‖H.moveTransportOver hG η U a (B z.1) π z.2 i.1 ((γ i.1).get i.2)‖ ≤ Real.exp R)
    (hcost : Fintype.card {j : P.1 // j.1.1.isLeft} * R ≤ (1 + A) * #(groupCubes P))
    {M : 𝔅 → ℝ} (hM : ∀ z ∈ memberDomain P x ρ k,
      ∀ j, ‖I (H z.2 (B z.1)) (groupMember P j)‖ ≤ M (groupMember P j)) :
    ‖h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
      (fun s ↦ I (H s (B 1))) S P‖ ≤ Real.exp (A * #(groupCubes P)) *
        (∏ C, x C / ρ * Real.exp (-(k - 2) * #C.1)) * ∏ j, M (groupMember P j) := by
  let u := fun t ↦ H.moveTransportOver hG η U a (B t) π
  let Φ := fun t p ↦ h.blockTensor P (u t p) (I (H p (B t)))
  have hΦ (t) (ht : t ∈ tensorDisc x ρ) (p)
      (hp : p ∈ openPolydisc (groupCubes P) (Real.exp k)) :
      AnalyticAt ℂ (fun z ↦ Φ z.1 z.2) (t, p) := by
    refine h.analyticAt_blockTensor P (x := (t, p))
      (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) (u := fun z ↦ u z.1 z.2)
      (Y := fun z ↦ I (H z.2 (B z.1))) (fun c b ↦ ?_) (hI (t, p) ⟨ht, hp⟩)
    exact LocalisationField.analyticAt_moveTransportOver hG η U a π c b (hW (t, p) ⟨ht, hp⟩)
  have hn : ∑ C : GroupComponent P, #C.1 = #(groupCubes P) := by
    rw [sum_coe_sort, Finpartition.sum_card_parts]
  have hx (C) : 0 ≤ x C := by
    simpa using (norm_nonneg _).trans_eq (hscale 1 C)
  have he : 1 < Real.exp k := Real.one_lt_exp_iff.2 (by linarith)
  rw [h.groupTensor_eq_coeff P τ]
  refine norm_coeff_one_le_prod_div_mul_prod (σ := groupCubes P) (n := fun C ↦ #C.1)
    (Φ := Φ) (U := fun j ↦ M (groupMember P j)) hn hk hρ hx
    (fun t p j ↦ I (H p (B t)) (groupMember P j)) (fun t ht p hp ↦ ?_)
    (fun p hp t ht ↦ ?_) (fun t ht C hC ↦ ?_) (fun t ht p hp ↦ hM (t, p) ⟨ht, hp⟩)
    (fun t ht p hp ↦ ?_)
  · exact (hΦ t ht p hp).comp (analyticAt_const.prod analyticAt_id)
  · have hp' := unitBox_subset_openPolydisc he hp
    exact ((hΦ t ht p hp').comp (f := fun w ↦ (w, p))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · obtain ⟨i, hi⟩ := Finpartition.nonempty_of_mem_parts _ C.2
    have hiσ : i ∈ groupCubes P := by
      have hsub : C.1 ⊆ groupCubes P := by
        simpa using ((wallGraph (ZMod g.num)).componentsIn (groupCubes P)).le C.2
      exact hsub hi
    refine ⟨i, hiσ, fun p hp ↦ ?_⟩
    have hz (μ y) (hy : Δ' μ y ∈ C.1) : B t μ y = 0 := by
      apply norm_le_zero_iff.mp
      exact (norm_apply_le_norm_cubeIndicator (Finset.mem_coe.2 hy)).trans_eq
        ((hscale t C).trans hC)
    unfold Φ u LocalisationField.moveTransportOver
    simp only [hH.toFun_update_eq_of_zero (hB t ht) C.2 hz hi hp]
  · exact (h.norm_blockTensor_le P (u t p) _ (hu (t, p) ⟨ht, hp⟩)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcost)
        (prod_nonneg fun _ _ ↦ norm_nonneg _))

end IsArcFamily

end CoreLean.WilsonLoop
