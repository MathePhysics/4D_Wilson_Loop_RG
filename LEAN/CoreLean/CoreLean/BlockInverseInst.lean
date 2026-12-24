module

public import CoreLean.BlockInverseAt

@[expose] public section

/-! # `lem:block-inverse-walks`: the objects of the shifted parametrix

BALABAN_CORE.tex, l. 10325–10341, with the shifted operator. The family of `lem:parametrix-walks` is the union of the
terms `𝒴_ι` (on `I`) and the complement terms `𝒵_{□'}` (on the cubes of `𝒟`, with the walks `((□', 0))`, `walkZ`)
(`Aterm`, `Awalk`); `I_□` is the set of the indices whose walk lies in `□̃^{32L}` (`Isq`); the local operator is
`F_□ = 1_□(Σ_{ι ∈ I_□}𝒜_ι)1_□` (`Fsh`) and `Γ_□ = gamOf S_□ F_□` (`Γsh`). At a pair admissible on `□̃^{32L}` the sum
splits into the terms `𝒴_ι`, `ι ∈ I_□`, and the complement terms, which on `S_□` add up to `Σ_□'𝒵_□'` (`Fsh_eq_split`).
Also: a family on `𝔔` is a family on every `𝔔' ⊂ 𝔔` (`IsWalkFamily.mono`), and the spacing factor of the inverse on
`S_□` is `a_c^{-3}a_{c'} ≤ L³a_{j(c₋)}^{-2}` (`spacing_inv_le`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **A family on `𝔔` is a family on every `𝔔' ⊂ 𝔔`**: admissibility for `𝔔'` implies that for `𝔔`. -/
theorem IsWalkFamily.mono {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : ∀ q r, 𝔔' q r ⊆ 𝔔 q r) {B : ℝ} {p : ℤ}
    {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) : IsWalkFamily G κ₁ κ₂ 𝔔' B p δ ω b K := by
  have hadm : ∀ Y Φ, Admissible hD RW 𝔔' Y Φ → Admissible hD RW 𝔔 Y Φ :=
    fun Y Φ h q r hq hr hsub => h𝔔 q r (h q r hq hr hsub)
  exact ⟨hK.b_nonneg, fun ι Φ hΦ => hK.reads_last ι Φ (hadm _ _ hΦ),
    fun ι Φ hΦ => hK.vanishes_first ι Φ (hadm _ _ hΦ), fun ι Φ hΦ => hK.bound ι Φ (hadm _ _ hΦ), hK.local_quad,
    fun ι U v _ _ _ φ hv hΦ => hK.holo ι U v φ hv (hadm _ _ hΦ),
    fun ι Φ u hu hΦ hΦu => hK.covariant ι Φ u hu (hadm _ _ hΦ) (hadm _ _ hΦu), hK.majorant⟩

/-- `𝔔_Y(□, r) ⊂ 𝔔_u(□, r)`. -/
lemma QY_sub_Qu (G : GaugeGroup N) (ccube cE : ℝ) (RX : ℕ) (q : Cube S hM hR) (r : ℕ) :
    QY (hM := hM) (hR := hR) G ccube cE RX q r ⊆ Qu (hM := hM) (hR := hR) G ccube q r := by
  intro Φ h
  unfold Qu
  unfold QY at h
  split_ifs with h0
  · rw [if_pos h0] at h
    exact h.1
  · exact Set.mem_univ _

/-- The cubes of the Dirichlet domain. -/
abbrev DCube (hD : GridDirichlet S hM hR ΩD) := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}

variable (hD RW) in
/-- **The walk `((□, r))` of one cube.** -/
def walk1 (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (r : ℕ) (hr : r ≤ RW) : RWalk hD RW :=
  ⟨[(q, r)], List.cons_ne_nil _ _, fun c hc => by
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨hq, hr⟩, List.isChain_singleton _⟩

variable (hD RW) in
/-- The walks `((□', 0))` of the complement terms. -/
def walkZ : DCube hD → RWalk hD RW := fun q => walk1 hD RW q.1 q.2 0 (Nat.zero_le _)

lemma walkZ_cubes (q : DCube hD) : (walkZ hD RW q).cubes = [(q.1, 0)] := rfl

/-- **The spacing factor of the inverse on `𝐁_□`**: `a_c^{-3}a_{c'} ≤ L³a_{j(c₋)}^{-2}`. -/
theorem spacing_inv_le (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {c c' : LBond S} (hc : cm c ∈ enl q 0)
    (hc' : cm c' ∈ enl q 0) :
    (c.ac ^ 3)⁻¹ * c'.ac ≤ (S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) := by
  have hs := scale_of_enl0 hD hq hR2 hc
  have hs' := scale_of_enl0 hD hq hR2 hc'
  have hl := layer_scale hRM c
  have hl' := layer_scale hRM c'
  have hexp : 2 * S.toDomSeq.sc (cm c) + c'.scale ≤ 3 * c.scale + 3 := by
    have h1 : S.toDomSeq.sc (cm c) ≤ c.scale := hl.1
    have h2 : c'.scale ≤ S.toDomSeq.sc (cm c') + 1 := hl'.2
    omega
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hac := c.ac_pos
  have hv := vectorBlockSpacing_pos S (cm c)
  have key : c'.ac * vectorBlockSpacing S (cm c) ^ 2 ≤ (S.L : ℝ) ^ 3 * c.ac ^ 3 := by
    rw [ac_eq, ac_eq, vectorBlockSpacing]
    calc SequenceAverages.a0 S * (S.L : ℝ) ^ c'.scale *
          (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc (cm c)) ^ 2
        = SequenceAverages.a0 S ^ 3 * (S.L : ℝ) ^ (2 * S.toDomSeq.sc (cm c) + c'.scale) := by ring
      _ ≤ SequenceAverages.a0 S ^ 3 * (S.L : ℝ) ^ (3 * c.scale + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hexp) (by positivity)
      _ = (S.L : ℝ) ^ 3 * (SequenceAverages.a0 S * (S.L : ℝ) ^ c.scale) ^ 3 := by ring
  calc (c.ac ^ 3)⁻¹ * c'.ac = c'.ac / c.ac ^ 3 := by ring
    _ ≤ (S.L : ℝ) ^ 3 / vectorBlockSpacing S (cm c) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hac 3) (pow_pos hv 2)]; exact key
    _ = (S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat]; ring

variable {G : GaugeGroup N} (hG : G.LieInput)

variable (hD) in
/-- **The terms of the shifted family**: `𝒴_ι` on `I`, the complement terms `𝒵_□'` on `𝒟`. -/
def Aterm (m : ℝ) {I : Type} (KY : I → Quad S N → Dat) : I ⊕ DCube hD → Quad S N → Dat :=
  Sum.elim KY (fun q _ => zop hG m hD q.1)

variable (hD RW) in
/-- The walks of the shifted family. -/
def Awalk {I : Type} (ωY : I → RWalk hD RW) : I ⊕ DCube hD → RWalk hD RW := Sum.elim ωY (walkZ hD RW)

variable (hD RW) in
/-- **`I_□`**: the indices whose walk lies in `□̃^{32L}`. -/
def Isq {I : Type} (ωY : I → RWalk hD RW) (q : Cube S hM hR) : Set (I ⊕ DCube hD) :=
  {ι | (Awalk hD RW ωY ι).X ⊆ enl q (32 * S.L)}

variable (hD RW) in
/-- **The local operator** `F_□ = 1_□(Σ_{ι ∈ I_□}𝒜_ι)1_□` on `S_□` (`sBonds (sq0 q)`). -/
def Fsh (m : ℝ) {I : Type} (KY : I → Quad S N → Dat) (ωY : I → RWalk hD RW) (q : Cube S hM hR) (Φ : Quad S N) :
    Dat :=
  (restrBonds (sBonds (sq0 (ΩD := ΩD) q))).comp
    ((∑' ι : Isq hD RW ωY q, Aterm hD hG m KY ι.1 Φ).comp (restrBonds (sBonds (sq0 (ΩD := ΩD) q))))

variable (hD RW) in
/-- **`Γ_□`**: the inverse of `F_□` on `S_□`, at every pair. -/
def Γsh (m : ℝ) {I : Type} (KY : I → Quad S N → Dat) (ωY : I → RWalk hD RW) (q : Cube S hM hR) (Φ : Quad S N) :
    Dat :=
  gamOf (sBonds (sq0 (ΩD := ΩD) q)) (Fsh hD RW hG m KY ωY q Φ)

/-- The indices of `I_□` split into those of the terms `𝒴_ι` and those of the complement terms. -/
def eIsq {I : Type} (ωY : I → RWalk hD RW) (q : Cube S hM hR) :
    (↥{ι : I | (ωY ι).X ⊆ enl q (32 * S.L)}) ⊕ (↥{q' : DCube hD | (walkZ hD RW q').X ⊆ enl q (32 * S.L)}) ≃
      ↥(Isq hD RW ωY q) where
  toFun := Sum.elim (fun t => ⟨Sum.inl t.1, t.2⟩) (fun t => ⟨Sum.inr t.1, t.2⟩)
  invFun := fun ι => match ι with
    | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, h⟩
    | ⟨Sum.inr j, h⟩ => Sum.inr ⟨j, h⟩
  left_inv := by rintro (⟨i, h⟩ | ⟨j, h⟩) <;> rfl
  right_inv := by rintro ⟨(i | j), h⟩ <;> rfl

/-- **The split of `F_□`** at a pair where the terms `𝒴_ι`, `ι ∈ I_□`, are summable: `F_□ = 1_□(Σ_{I_□}𝒴_ι + Σ𝒵)1_□`. -/
theorem Fsh_eq_split (m : ℝ) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {I : Type}
    (KY : I → Quad S N → Dat) (ωY : I → RWalk hD RW) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N)
    (hsum : Summable fun t : ↥{ι : I | (ωY ι).X ⊆ enl q (32 * S.L)} => KY t.1 Φ) :
    Fsh hD RW hG m KY ωY q Φ = (restrBonds (sBonds (sq0 (ΩD := ΩD) q))).comp
      (((∑' t : ↥{ι : I | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 Φ) + zsum hG m hD).comp
        (restrBonds (sBonds (sq0 (ΩD := ΩD) q)))) := by
  set T := sBonds (sq0 (ΩD := ΩD) q) with hT
  set IqZ := {q' : DCube hD | (walkZ hD RW q').X ⊆ enl q (32 * S.L)} with hIqZ
  -- the sum over `I_□`
  have h2 : HasSum (fun t : IqZ => zop hG m hD t.1.1) (∑ t : IqZ, zop hG m hD t.1.1) := hasSum_fintype _
  have hsplit : ∑' ι : Isq hD RW ωY q, Aterm hD hG m KY ι.1 Φ =
      (∑' t : ↥{ι : I | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 Φ) + ∑ t : IqZ, zop hG m hD t.1.1 := by
    have h := HasSum.sum (f := (fun ι : Isq hD RW ωY q => Aterm hD hG m KY ι.1 Φ) ∘ eIsq ωY q) hsum.hasSum h2
    exact ((eIsq ωY q).hasSum_iff.mp h).tsum_eq
  -- the complement terms of `I_□`
  have hZ : ∑ t : IqZ, zop hG m hD t.1.1 = ∑ q' ∈ Finset.univ.filter
      (fun q' : DCube hD => enl q'.1 9 ⊆ enl q (32 * S.L)), zop hG m hD q'.1 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q' : DCube hD => enl q'.1 9 ⊆ enl q (32 * S.L)))
      (p := fun q' => q' ∈ IqZ) (fun q' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIqZ, Set.mem_setOf_eq,
          X_single (walkZ_cubes q')]) (fun q' => zop hG m hD q'.1)]
  have hT0 : ∀ c ∈ T, cm c ∈ enl q 0 := fun c hc => (mem_sBonds_sq0 hc).2
  have hz := restr_zsum_eq hG (hD := hD) m hsepR hq T hT0
  simp only [Fsh, hsplit, hZ, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [hz]

end WalkFamilies
end CoreLean

end
