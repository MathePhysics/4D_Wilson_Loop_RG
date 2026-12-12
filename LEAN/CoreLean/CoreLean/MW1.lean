import CoreLean.BIS1

/-! # `lem:minimiser-walks`(i)–(iii) on one sequence

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10384–10406) and its proof (l. 10410–10418). Each family is a product of
three families, by `lem:walk-expansion-product`(i) twice (`prod3`): the last two at a rate `δ`, then the first with
these at a rate `δ' ≤ δ/2`.
(i) `G_π·Q^*h̄²·(QG_πQ^*)^{-1}`: `δ = 2^{-3}δ_D`, `δ' = 2^{-4}δ_D`, `(C_H, -1, 2^{-5}δ_D)`;
(ii) `G·Q^*h̄²·Y^{-1}`: `δ = 2^{-3}θ_Γ`, `δ' = 2^{-4}θ_Γ`, `(C_{H₀}, -1, 2^{-5}θ_Γ)`, terms depending on `𝐔` only;
(iii) `(QG_πQ^*)^{-1}·Qh²·W'`: `δ = δ_π`, `δ' = 2^{-3}δ_D`, `(C'_T, 0, 2^{-4}δ_D)`; the output of a term vanishes at
the bonds `c` with `c₋ ∉ □̃⁰`, `□` the first cube of its walk, if the terms of the family of `(QG_πQ^*)^{-1}` have this
property (their first factor is `h̄_□Γ_□h̄_□`: `block_inverse_iv_supp`, `pb_supp`).
The generic `WalkLemmaStatements.MinimiserWalksStatement` lacks two hypotheses used here (FINDINGS 9 Dec, 07:55):
`θ_Γ ≤ 2δ₀` (the families of `G` and `Q^*h̄²` have the rate `δ₀/4`, used at `2^{-3}θ_Γ`), and, for the vanishing in
(iii), the support of the terms of the family of `(QG_πQ^*)^{-1}`.
* `RWalk.first_of_append'`, `prod3`, `pb_supp`, `minimiser_walks_i_iii`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

lemma RWalk.first_of_append' {ω a : RWalk hD RW} {l : List (Cube S hM hR × ℕ)} (h : ω.cubes = a.cubes ++ l) :
    ω.first = a.first := by
  unfold RWalk.first
  simp only [h]
  exact List.head_append_of_ne_nil a.ne

variable [NeZero N] {G : GaugeGroup N}

open Classical in
/-- **Products of three families**, `lem:walk-expansion-product`(i) twice: `K₂K₃` at the rate `δ`, then `K₁(K₂K₃)` at a
rate `δ' ≤ δ/2`. -/
theorem prod3 (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄]
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] [FiniteDimensional ℂ E₃] [FiniteDimensional ℂ E₄]
    {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {κ₃ : ObjKind (N := N) (S := S) E₃}
    {κ₄ : ObjKind (N := N) (S := S) E₄} (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm)
    (hκ₄ : κ₄.IsBlockNorm) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {B₁ B₂ B₃ δ δ' : ℝ} {p₁ p₂ p₃ : ℤ} (hδ : 0 < δ) (hδ' : 0 < δ') (hδδ : δ' ≤ δ / 2)
    (hr : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hl : 4 * |(p₃ : ℝ)| * Real.log S.L ≤ δ * RM)
    (hr' : (S.toContSeq).r1 (1 / 4) δ' ≤ RM) (hl' : 4 * |((p₂ + p₃ : ℤ) : ℝ)| * Real.log S.L ≤ δ' * RM)
    {I₁ I₂ I₃ : Type} {ω₁ : I₁ → RWalk hD RW} {b₁ : I₁ → ℝ} {K₁ : I₁ → Quad S N → E₃ →L[ℂ] E₄}
    {ω₂ : I₂ → RWalk hD RW} {b₂ : I₂ → ℝ} {K₂ : I₂ → Quad S N → E₂ →L[ℂ] E₃}
    {ω₃ : I₃ → RWalk hD RW} {b₃ : I₃ → ℝ} {K₃ : I₃ → Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : IsWalkFamily G κ₃ κ₄ 𝔔 B₁ p₁ δ' ω₁ b₁ K₁) (h₂ : IsWalkFamily G κ₂ κ₃ 𝔔 B₂ p₂ δ ω₂ b₂ K₂)
    (h₃ : IsWalkFamily G κ₁ κ₂ 𝔔 B₃ p₃ δ ω₃ b₃ K₃) :
    let J := {t : I₁ × I₂ × I₃ // (ω₁ t.1).Linked (ω₂ t.2.1) ∧ (ω₂ t.2.1).Linked (ω₃ t.2.2)}
    let K := fun (t : J) (Φ : Quad S N) => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))
    ∃ ω : J → RWalk hD RW,
      (∀ t, (ω t).cubes = (ω₁ t.1.1).cubes ++ (ω₂ t.1.2.1).cubes ++ (ω₃ t.1.2.2).cubes) ∧
      (∃ b : J → ℝ, IsWalkFamily G κ₁ κ₄ 𝔔
        ((S.toContSeq).c1 (1 / 4) δ' * (S.L : ℝ) ^ (p₂ + p₃).natAbs * countN2 S.L RW * B₁ *
          ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p₃.natAbs * countN2 S.L RW * B₂ * B₃))
        (p₁ + (p₂ + p₃)) (δ' / 2) ω b K) ∧
      ∀ (Φ : Quad S N) (A₁ : E₃ →L[ℂ] E₄) (A₂ : E₂ →L[ℂ] E₃) (A₃ : E₁ →L[ℂ] E₂), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K₁ Φ A₁ → IsWalkExpansion K₂ Φ A₂ → IsWalkExpansion K₃ Φ A₃ →
        IsWalkExpansion K Φ (A₁.comp (A₂.comp A₃)) := by
  intro J K
  obtain ⟨Pi, -⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨-, ω₂₃, hc₂₃, hf₂₃, hx₂₃⟩ := Pi κ₁ κ₂ κ₃ hκ₁ hκ₂ hκ₃ 𝔔 B₂ B₃ p₂ p₃ δ ω₂ b₂ K₂ ω₃ b₃ K₃ h₂ h₃ hδ hr hl
  have hf₂₃' := hf₂₃.mono_rate hκ₁.nonneg (show δ' ≤ δ / 2 from hδδ)
  obtain ⟨-, ω', hc', hf', hx'⟩ := Pi κ₁ κ₃ κ₄ hκ₁ hκ₃ hκ₄ 𝔔 B₁ _ p₁ (p₂ + p₃) δ' ω₁ b₁ K₁ ω₂₃ _ _ h₁ hf₂₃' hδ'
    hr' hl'
  have hlink : ∀ (a : I₁) (r : {r : I₂ × I₃ // (ω₂ r.1).Linked (ω₃ r.2)}),
      (ω₁ a).Linked (ω₂₃ r) ↔ (ω₁ a).Linked (ω₂ r.1.1) := fun a r =>
    RWalk.linked_congr rfl (RWalk.first_of_append (hc₂₃ r))
  let e : J ≃ {q : I₁ × {r : I₂ × I₃ // (ω₂ r.1).Linked (ω₃ r.2)} // (ω₁ q.1).Linked (ω₂₃ q.2)} :=
    { toFun := fun t => ⟨(t.1.1, ⟨(t.1.2.1, t.1.2.2), t.2.2⟩), (hlink _ _).2 t.2.1⟩
      invFun := fun q => ⟨(q.1.1, q.1.2.1.1, q.1.2.1.2), (hlink _ _).1 q.2, q.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun t => ω' (e t), fun t => ?_, ⟨_, hf'.equiv e⟩, fun Φ A₁ A₂ A₃ hΦ e₁ e₂ e₃ => ?_⟩
  · rw [hc', hc₂₃, List.append_assoc]
    rfl
  · exact (hx' Φ A₁ _ hΦ e₁ (hx₂₃ Φ A₂ A₃ hΦ e₂ e₃)).equiv e

/-- **The support of the terms of the family of `lem:perturbed-block-inverse`**: if the output of every term of the
family of `Y⁻¹` vanishes at the bonds `c` with `c₋ ∉ □̃⁰`, `□` the first cube of its walk, so does that of every term of
the family of the lemma, whose first factor is a term of the family of `Y⁻¹` with the same first cube. -/
lemma pb_supp {IY JP : Type} {ωY : IY → RWalk hD RW} {KY : IY → Quad S N → E →L[ℂ] E}
    (hYs : ∀ κ Φ f (c : LBond S), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    {w₁ : JP → IY} {T : JP → Quad S N → E →L[ℂ] E} {L : JP → List (Cube S hM hR × ℕ)} {ω' : IY ⊕ JP → RWalk hD RW}
    (hc : ∀ w, (ω' (Sum.inr w)).cubes = (ωY (w₁ w)).cubes ++ L w) (hc0 : ∀ κ, (ω' (Sum.inl κ)).cubes = (ωY κ).cubes) :
    ∀ i Φ f (c : LBond S), cm c ∉ enl (ω' i).first.1 0 →
      Sum.elim (fun κ Φ => KY κ Φ) (fun w Φ => (KY (w₁ w) Φ).comp (T w Φ)) i Φ f c = 0 := by
  rintro (κ | w) Φ f c hcm
  · have h : (ω' (Sum.inl κ)).first = (ωY κ).first := by
      unfold RWalk.first
      simp only [hc0 κ]
    rw [h] at hcm
    exact hYs κ Φ f c hcm
  · rw [RWalk.first_of_append' (hc w)] at hcm
    exact hYs (w₁ w) Φ _ c hcm

/-- The conditions of `prod3` from `M` large for a rate (`LargeFor`). -/
lemma large_r1 {δ : ℝ} (h : LargeFor (S := S) δ) {k : ℕ} (hk : k ≤ 20) :
    (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM := (h k hk).1

lemma large_log {δ : ℝ} (h : LargeFor (S := S) δ) {k : ℕ} (hk : k ≤ 20) {p : ℤ} (hp : |(p : ℝ)| ≤ 4) :
    4 * |(p : ℝ)| * Real.log S.L ≤ δ / 2 ^ k * RM := by
  have h16 := (h k hk).2.2
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have := mul_le_mul_of_nonneg_right hp hlog
  linarith

open Classical in
/-- **`lem:minimiser-walks`(i)**: `G_π·Q^*h̄²·(QG_πQ^*)^{-1}`, data to fields, `(C_H, -1, 2^{-5}δ_D)`. -/
theorem minimiser_walks_i (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ)
    {δ₀ θΓ Cπ Clf CXinv : ℝ} (hδ₀ : 0 < δ₀) (hθΓ : 0 < θΓ)
    (hLD : LargeFor (S := S) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {IP IQs IM : Type}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] F1}
    {ωM : IM → RWalk hD RW} {bM : IM → ℝ} {KM : IM → Quad S N → E →L[ℂ] E}
    (hP : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) ωP bP KP)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs)
    (hM' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXinv (-2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 8) ωM bM KM) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let CH := (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) * (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 *
      countN2 S.L RW ^ 2 * Cπ * Clf * CXinv
    let JH := {t : IP × IQs × IM // (ωP t.1).Linked (ωQs t.2.1) ∧ (ωQs t.2.1).Linked (ωM t.2.2)}
    let KH := fun (t : JH) (Φ : Quad S N) => (KP t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KM t.1.2.2 Φ))
    ∃ ωH : JH → RWalk hD RW,
      (∀ t, (ωH t).cubes = (ωP t.1.1).cubes ++ (ωQs t.1.2.1).cubes ++ (ωM t.1.2.2).cubes) ∧
      (∃ bH : JH → ℝ, IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) ωH bH KH) ∧
      ∀ (Φ : Quad S N) (Pop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1) (Mop' : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KP Φ Pop → IsWalkExpansion KQs Φ Qsop → IsWalkExpansion KM Φ Mop' →
        IsWalkExpansion KH Φ (Pop.comp (Qsop.comp Mop')) := by
  intro δD CH JH KH
  have dk := dataKind_isBlockNorm (N := N) S (dataKind_hRM hR)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have hδD : 0 < δD := lt_min (by positivity) (by positivity)
  have hδDπ : δD ≤ δ₀ / 2 ^ 18 / 4 := min_le_right _ _
  have hπ0 : 0 < δ₀ / 2 ^ 18 := by positivity
  have hP' := hP.mono_rate sk1.nonneg (show δD / 2 ^ 4 ≤ δ₀ / 2 ^ 18 by linarith)
  have hQs' := hQs.mono_rate dk.nonneg (show δD / 2 ^ 3 ≤ δ₀ / 4 by
    have : δ₀ / 2 ^ 18 ≤ δ₀ / 4 := div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num)
    linarith)
  have hM'' := hM'.congr_params rfl rfl (show δD / 8 = δD / 2 ^ 3 by norm_num)
  obtain ⟨ωH, hcH, ⟨bH, hfH⟩, hxH⟩ := prod3 (hD := hD) (G := G) h28 hsep dk dk sk1 fk1
    (show (0 : ℝ) < δD / 2 ^ 3 by positivity) (show (0 : ℝ) < δD / 2 ^ 4 by positivity)
    (show δD / 2 ^ 4 ≤ δD / 2 ^ 3 / 2 by ring_nf; exact le_rfl) (large_r1 hLD (by norm_num))
    (large_log hLD (by norm_num) (by norm_num)) (large_r1 hLD (by norm_num))
    (large_log hLD (by norm_num) (by norm_num)) hP' hQs' hM''
  refine ⟨ωH, hcH, ⟨bH, hfH.congr_params ?_ (by norm_num) (by ring)⟩, hxH⟩
  simp only [CH, Int.reduceNeg, Int.reduceAdd, Int.reduceAbs, Int.natAbs_neg]
  norm_num
  ring

open Classical in
/-- **`lem:minimiser-walks`(ii)**: `G·Q^*h̄²·Y^{-1}` on `𝔔_Y`, data to fields, `(C_{H₀}, -1, 2^{-5}θ_Γ)`, terms depending on
`𝐔` only; `θ_Γ ≤ 2δ₀` (the rate `δ₀/4` of `G` and `Q^*h̄²` is used at `2^{-3}θ_Γ`). -/
theorem minimiser_walks_ii (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ)
    {δ₀ θΓ Bw' Clf Cinv : ℝ} (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hLΓ : LargeFor (S := S) θΓ)
    {𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {IG IQsY IYi : Type}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F1 →L[ℂ] F1}
    {ωQsY : IQsY → RWalk hD RW} {bQsY : IQsY → ℝ} {KQsY : IQsY → Quad S N → E →L[ℂ] F1}
    {ωYi : IYi → RWalk hD RW} {bYi : IYi → ℝ} {KYi : IYi → Quad S N → E →L[ℂ] E}
    (hG' : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔Y Bw' 1 (δ₀ / 4) ωG bG KG)
    (hQsY : IsWalkFamily G (dataKind S) sourceKind1 𝔔Y Clf 0 (δ₀ / 4) ωQsY bQsY KQsY)
    (hYi : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωYi bYi KYi)
    (hGU : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KG ι Φ = KG ι Φ')
    (hQsYU : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQsY ι Φ = KQsY ι Φ')
    (hYiU : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KYi ι Φ = KYi ι Φ') :
    let CH0 := (S.toContSeq).c1 (1 / 4) (θΓ / 2 ^ 4) * (S.toContSeq).c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 *
      countN2 S.L RW ^ 2 * Bw' * Clf * Cinv
    let JH0 := {t : IG × IQsY × IYi // (ωG t.1).Linked (ωQsY t.2.1) ∧ (ωQsY t.2.1).Linked (ωYi t.2.2)}
    let KH0 := fun (t : JH0) (Φ : Quad S N) => (KG t.1.1 Φ).comp ((KQsY t.1.2.1 Φ).comp (KYi t.1.2.2 Φ))
    ∃ ωH0 : JH0 → RWalk hD RW,
      (∀ t, (ωH0 t).cubes = (ωG t.1.1).cubes ++ (ωQsY t.1.2.1).cubes ++ (ωYi t.1.2.2).cubes) ∧
      (∃ bH0 : JH0 → ℝ, IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔Y CH0 (-1) (θΓ / 2 ^ 5) ωH0 bH0 KH0) ∧
      (∀ t (Φ Φ' : Quad S N), Φ.U = Φ'.U → KH0 t Φ = KH0 t Φ') ∧
      ∀ (Φ : Quad S N) (Gop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1) (Yiop : E →L[ℂ] E), Admissible hD RW 𝔔Y Set.univ Φ →
        IsWalkExpansion KG Φ Gop → IsWalkExpansion KQsY Φ Qsop → IsWalkExpansion KYi Φ Yiop →
        IsWalkExpansion KH0 Φ (Gop.comp (Qsop.comp Yiop)) := by
  intro CH0 JH0 KH0
  have dk := dataKind_isBlockNorm (N := N) S (dataKind_hRM hR)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have hG'' := hG'.mono_rate sk1.nonneg (show θΓ / 2 ^ 4 ≤ δ₀ / 4 by linarith)
  have hQsY' := hQsY.mono_rate dk.nonneg (show θΓ / 2 ^ 3 ≤ δ₀ / 4 by linarith)
  have hYi' := hYi.congr_params rfl rfl (show θΓ / 8 = θΓ / 2 ^ 3 by norm_num)
  obtain ⟨ωH0, hcH0, ⟨bH0, hfH0⟩, hxH0⟩ := prod3 (hD := hD) (G := G) h28 hsep dk dk sk1 fk1
    (show (0 : ℝ) < θΓ / 2 ^ 3 by positivity) (show (0 : ℝ) < θΓ / 2 ^ 4 by positivity)
    (show θΓ / 2 ^ 4 ≤ θΓ / 2 ^ 3 / 2 by ring_nf; exact le_rfl) (large_r1 hLΓ (by norm_num))
    (large_log hLΓ (by norm_num) (by norm_num)) (large_r1 hLΓ (by norm_num))
    (large_log hLΓ (by norm_num) (by norm_num)) hG'' hQsY' hYi'
  refine ⟨ωH0, hcH0, ⟨bH0, hfH0.congr_params ?_ (by norm_num) (by ring)⟩, fun t Φ Φ' h => ?_, hxH0⟩
  · simp only [CH0, Int.reduceNeg, Int.reduceAdd, Int.reduceAbs, Int.natAbs_neg]
    norm_num
    ring
  · show (KG t.1.1 Φ).comp ((KQsY t.1.2.1 Φ).comp (KYi t.1.2.2 Φ)) =
      (KG t.1.1 Φ').comp ((KQsY t.1.2.1 Φ').comp (KYi t.1.2.2 Φ'))
    rw [hGU _ Φ Φ' h, hQsYU _ Φ Φ' h, hYiU _ Φ Φ' h]

open Classical in
/-- **`lem:minimiser-walks`(iii)**: `(QG_πQ^*)^{-1}·Qh²·W'`, sources in divergence form to data, `(C'_T, 0, 2^{-4}δ_D)`;
the output of a term vanishes at the bonds `c` with `c₋ ∉ □̃⁰`, `□` the first cube of its walk, if the terms of the family
of `(QG_πQ^*)^{-1}` have this property. -/
theorem minimiser_walks_iii (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ)
    {δ₀ θΓ Cπ Clf CXinv : ℝ} (hδ₀ : 0 < δ₀) (hθΓ : 0 < θΓ)
    (hLD : LargeFor (S := S) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hL0 : LargeFor (S := S) δ₀)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {IM IQ IW : Type}
    {ωM : IM → RWalk hD RW} {bM : IM → ℝ} {KM : IM → Quad S N → E →L[ℂ] E}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → F1 →L[ℂ] E}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → E3 →L[ℂ] F1}
    (hM' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXinv (-2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 8) ωM bM KM)
    (hQ : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hW : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) ωW bW KW)
    (hMs : ∀ j Φ f (c : LBond S), cm c ∉ enl (ωM j).first.1 0 → KM j Φ f c = 0) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let CT' := (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 *
      countN2 S.L RW ^ 2 * CXinv * Clf * Cπ
    let JT := {t : IM × IQ × IW // (ωM t.1).Linked (ωQ t.2.1) ∧ (ωQ t.2.1).Linked (ωW t.2.2)}
    let KT := fun (t : JT) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
    ∃ ωT : JT → RWalk hD RW,
      (∀ t, (ωT t).cubes = (ωM t.1.1).cubes ++ (ωQ t.1.2.1).cubes ++ (ωW t.1.2.2).cubes) ∧
      (∃ bT : JT → ℝ, IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) ωT bT KT) ∧
      (∀ t Φ s (c : LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0) ∧
      ∀ (Φ : Quad S N) (Mop' : E →L[ℂ] E) (Qop : F1 →L[ℂ] E) (Wop : E3 →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KM Φ Mop' → IsWalkExpansion KQ Φ Qop → IsWalkExpansion KW Φ Wop →
        IsWalkExpansion KT Φ (Mop'.comp (Qop.comp Wop)) := by
  intro δD CT' JT KT
  have dk := dataKind_isBlockNorm (N := N) S (dataKind_hRM hR)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have vk := divKind_isBlockNorm (N := N) (S := S) β
  have hδD : 0 < δD := lt_min (by positivity) (by positivity)
  have hδDπ : δD ≤ δ₀ / 2 ^ 18 / 4 := min_le_right _ _
  have hπ0 : 0 < δ₀ / 2 ^ 18 := by positivity
  have hQ' := hQ.mono_rate fk1.nonneg (show δ₀ / 2 ^ 18 ≤ δ₀ / 4 by
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))
  have hM'' := hM'.congr_params rfl rfl (show δD / 8 = δD / 2 ^ 3 by norm_num)
  obtain ⟨ωT, hcT, ⟨bT, hfT⟩, hxT⟩ := prod3 (hD := hD) (G := G) h28 hsep vk fk1 dk dk
    hπ0 (show (0 : ℝ) < δD / 2 ^ 3 by positivity) (show δD / 2 ^ 3 ≤ δ₀ / 2 ^ 18 / 2 by linarith)
    (large_r1 hL0 (k := 18) (by norm_num)) (large_log hL0 (k := 18) (p := 1) (by norm_num) (by norm_num))
    (large_r1 hLD (by norm_num)) (large_log hLD (by norm_num) (by norm_num)) hM'' hQ' hW
  refine ⟨ωT, hcT, ⟨bT, hfT.congr_params ?_ (by norm_num) (by ring)⟩, fun t Φ s c hc => ?_, hxT⟩
  · simp only [CT', Int.reduceAdd, Int.reduceAbs]
    norm_num
    ring
  · rw [RWalk.first_of_append' (a := ωM t.1.1) (l := (ωQ t.1.2.1).cubes ++ (ωW t.1.2.2).cubes)
      (by rw [hcT, List.append_assoc])] at hc
    exact hMs _ Φ _ c hc

end WalkFamilies
end CoreLean

end
