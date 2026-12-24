module

public import CoreLean.US5a

@[expose] public section

/-! # `lem:perturbed-block-inverse` with the family of `(Y + 𝒵)^{-1} - Y^{-1}`

BALABAN_CORE.tex, `lem:perturbed-block-inverse` and its use in the proof of `lem:unit-second-entry`, "The inverse of
the block form": the family of `(QG₁Q^*)^{-1}` consists of the family of `Y^{-1}` and of products "whose family has a
constant `Cγ`, by the computation of its proof", which are an expansion of `(QG₁Q^*)^{-1} - Y^{-1}`. The statement of
`PerturbedBlockInverseStatementT` gives the union only, with the constant `C_inv(1 + c₁)`; `pbi_split` gives the products
`Y^{-1}_κ𝒲_{κ₁}⋯𝒲_{κ_m}` alone, with the constant `c₁(¼, δ_D/4)N''C_inv·2θ_{ZY}` (proportional to `θ_Z`), and their
expansion of `(Y + 𝒵)^{-1} - Y^{-1}`. The proof is that of `perturbed_block_inverse_T`.
* `pbi_split`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N}

open Classical in
/-- **The products of `lem:perturbed-block-inverse` alone**, with their constant and their expansion of
`(Y + 𝒵)^{-1} - Y^{-1}`. -/
theorem pbi_split (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    (Cinv θΓ θZ δ' : ℝ) (hCinv : 0 ≤ Cinv) (hθΓ : 0 < θΓ) (hδ' : 0 < δ')
    (hpar : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) δ' / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) δ' / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ min (θΓ / 8) δ' / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) δ' / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) δ') * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ) ≤ 1 / 2)
    {IY IZ : Type} (ωY : IY → RWalk hD RW) (bY : IY → ℝ)
    (KY : IY → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat))
    (ωZ : IZ → RWalk hD RW) (bZ : IZ → ℝ)
    (KZ : IZ → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat))
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (hZ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 δ' ωZ bZ KZ) :
    let δD := min (θΓ / 8) δ'
    let θZY := (S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ
    let E := SequenceIndex.LBond S → Mat
    ∃ bP : pbJP ωY ωZ → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        ((S.toContSeq).c1 (1 / 4) (δD / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * Cinv * (2 * θZY))
        (-2) (δD / 8) (pbJPW ωY ωZ) bP (fun w Φ => pbK (ωY := ωY) (ωZ := ωZ) KY KZ (Sum.inr w) Φ) ∧
      ∀ (Φ : Quad S N) (Yop Yinv Zop : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ →
        Yop.comp Yinv = ContinuousLinearMap.id ℂ E → Yinv.comp Yop = ContinuousLinearMap.id ℂ E →
        IsWalkExpansion KY Φ Yinv → IsWalkExpansion KZ Φ Zop →
        ∃ Inv : E →L[ℂ] E, (Yop + Zop).comp Inv = ContinuousLinearMap.id ℂ E ∧
          Inv.comp (Yop + Zop) = ContinuousLinearMap.id ℂ E ∧ IsWalkExpansion (fun w Φ => pbK (ωY := ωY) (ωZ := ωZ) KY KZ (Sum.inr w) Φ) Φ (Inv - Yinv) := by
  intro δD θZY E
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let JW := {t : IZ × IY // (ωZ t.1).Linked (ωY t.2)}
  let KW := fun (t : JW) (Φ : Quad S N) => -((KZ t.1.1 Φ).comp (KY t.1.2 Φ))
  let JP := {w : IY × List JW // w.2 ≠ [] ∧ (w.2.head?.elim True fun t => (ωY w.1).Linked (ωZ t.1.1)) ∧
    w.2.IsChain fun t t' => (ωY t.1.2).Linked (ωZ t'.1.1)}
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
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
  have hfPe := (hfP.equiv e).congr_params rfl (show (-2 : ℤ) + 0 = -2 by norm_num)
    (show δD / 4 / 2 = δD / 8 by ring)

  have hwe : ∀ w, (ωP (e w)).cubes = (pbJPW ωY ωZ w).cubes := fun w => by
    rw [hcP (e w), hc3, pbJPW_cubes]
    show (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωW t).cubes).flatten = _
    simp only [hcW]
  refine ⟨_, hfPe.congr_walks' hwe, ?_⟩
  intro Φ Yop Yinv Zop hΦ hYY1 hYY2 hYx hZx
  have hWx : IsWalkExpansion KW Φ (-(Zop.comp Yinv)) := fun f => by
    have := (hxW Φ Zop Yinv hΦ hZx hYx f).neg
    simpa only [KW, ContinuousLinearMap.neg_apply] using this
  obtain ⟨Inv', h1, h2, hprod⟩ := hx3 Φ _ hΦ hWx
  have hPx := (hxP Φ Yinv _ hΦ hYx hprod).equiv e
  obtain ⟨i1, i2⟩ := pb_inverse (Yop := Yop) (Yinv := Yinv) (Zop := Zop) (Inv' := Inv') hYY1 hYY2 h1 h2
  refine ⟨Yinv.comp Inv', i1, i2, ?_⟩
  have heq : Yinv.comp Inv' - Yinv = Yinv.comp (Inv' - ContinuousLinearMap.id ℂ E) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
  rw [heq]
  exact hPx

end WalkFamilies
end CoreLean

end
