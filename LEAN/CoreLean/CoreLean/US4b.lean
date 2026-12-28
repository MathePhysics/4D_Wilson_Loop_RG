module

public import CoreLean.TW13
public import CoreLean.FamE

@[expose] public section

/-! # `lem:unit-second-entry`, US4b: the families of `𝔡` and of `G𝒫^T`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The transposed projection on the left of `G`": with
`𝔡(s) = (0, RG'D^*_𝐔s, 0)`, a source in divergence form whose only component is a `0`-form, the family of `𝔡` is formed
from the terms `s ↦ h²_□s_μ` of one cube (sources to sources, `p = 0`), the families of `k ↦ (0, G'D^*_{𝐔,μ}k, 0)` of
`lem:scalar-walk-expansion`(ii) (`p = 0`), the terms `𝒮_□` (`p = 1`) and `𝒞_□` (`p = 0`) of the proof of
`lem:vertex-walks`, and the family of `P` of `lem:projection-walks` (`p = -1`):
`(0, RG'D^*s, 0) = (0, G'D^*s, 0) - Σ_□𝒞_□PΣ_{□'}𝒮_{□'}(0, G'D^*s, 0)`, the exponents adding up to `0`. With
`G𝒫^Ts = Gs - Gf_{𝔡(s)}`, the family of `G` and the negated products of the family of `𝔰 ↦ Gf_𝔰`
(`lem:divergence-walks`) with that of `𝔡` form a family from sources to fields with the exponent `1`.
Here for given families with their expansions (`FamX`):
* `hprojL`, its (W1)–(W2) and `hproj_family`: the terms `s ↦ h²_□s_μ`, `(1, 0, δ)`, and `hproj_sum`: `Σ_□h²_□s_μ = s_μ`;
* `FamX.sum4`: the sum over the four directions;
* `dfrak_family`: the family of `A - 𝒞(P(𝒮A))`, `A = Σ_μT_μH_μ`;
* `gpt_family`: the family of `G - G_f∘𝔡`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators
open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F0" => Fine → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

section HProj

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The term `s ↦ h²_□s_μ`** from sources (`1`-forms) to sources (`0`-forms). -/
def hprojL (q : Cube S hM hR) (μ : Fin 4) : F1 →L[ℂ] F0 :=
  LinearMap.toContinuousLinearMap (hmulL (h2D hD q) ∘ₗ (LinearMap.proj μ : F1 →ₗ[ℂ] F0))

lemma hprojL_apply (q : Cube S hM hR) (μ : Fin 4) (s : F1) (x : Fine) :
    hprojL hD q μ s x = ((h2D hD q x : ℝ) : ℂ) • s μ x := rfl

lemma hproj_reads (q : Cube S hM hR) (μ : Fin 4) (s : F1) :
    hprojL hD q μ s = hprojL hD q μ ((sourceKind1 (N := N) (S := S)).rest (enl q 4) s) := by
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • s μ x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then s μ x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

lemma hproj_van (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (μ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (s : F1) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    (sourceKind (N := N) (S := S)).blk U (hprojL hD q μ s) y = 0 := by
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
  have h0 := (hWDir_zero_blk_far hD hq y hy hx 0).1
  have e : hprojL hD q μ s x = 0 := by
    rw [hprojL_apply]
    simp [h2D, h0]
  simp [e]

lemma hproj_bound [NeZero N] (q : Cube S hM hR) (μ : Fin 4) (U : Config N (SequenceAverages.N0 S)) (s : F1)
    (y : WalkLocal.Bp S) :
    (sourceKind (N := N) (S := S)).blk U (hprojL hD q μ s) y ≤
      1 * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) * (sourceKind1 (N := N) (S := S)).blk U s y := by
  rw [zpow_zero, mul_one, one_mul]
  have hN0 : 0 ≤ (sourceKind1 (N := N) (S := S)).blk U s y := (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U s y
  refine supSet_le_of _ _ hN0 fun x hx => ?_
  have h1 : ‖fun i => s i x‖ ≤ (sourceKind1 (N := N) (S := S)).blk U s y := blk_source_le U 0 s y hx
  have hh : |h2D hD q x| ≤ 1 := by
    have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    have : |hWDir S hM hR hD q x| ≤ 1 := by rw [abs_of_nonneg h'.1]; exact h'.2
    simp only [h2D, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  refine (pi_norm_le_iff_of_nonneg hN0).2 fun _ => ?_
  rw [hprojL_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |h2D hD q x| * ‖s μ x‖ ≤ 1 * ‖s μ x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (norm_le_pi_norm (fun i => s i x) μ).trans h1

lemma hproj_cov (q : Cube S hM hR) (μ : Fin 4) (u : Fine → GLN) (s : F1) :
    hprojL hD q μ ((sourceKind1 (N := N) (S := S)).act u s) =
      (sourceKind (N := N) (S := S)).act u (hprojL hD q μ s) := by
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (s μ x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • s μ x)
  rw [Ad_smul]

/-- **The family of the terms `s ↦ h²_□s_μ`** with the walks `(□)`: the constants `(1, 0, δ)`. -/
theorem hproj_family [NeZero N] (RW : ℕ) {G : GaugeGroup N} (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    {δ : ℝ} (hδ : 0 ≤ δ) (μ : Fin 4)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G sourceKind1 sourceKind 𝔔 1 0 δ ω (fun _ => 1) (fun q _ => hprojL hD q.1 μ) := by
  refine oneCube_family_self sourceKind1 sourceKind 𝔔 Subtype.val Subtype.val_injective ω hω _ zero_le_one 0 hδ
    (fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y) (fun q Φ _ f => ?_)
    (fun q Φ _ f y hy => ?_) (fun q Φ _ f y _ => ?_) (fun q Φ Φ' _ => rfl) (fun q U v _ => analyticAt_const)
    (fun q Φ u _ _ _ f => ?_)
  · exact hproj_reads hD q.1 μ f
  · exact hproj_van hD q.1 q.2 μ Φ.U f y hy
  · exact hproj_bound hD q.1 μ Φ.U f y
  · exact hproj_cov hD q.1 μ u f

/-- **`Σ_□h²_□s_μ = s_μ`** for `s_μ` which vanishes outside `Ω_D`. -/
lemma hproj_sum {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (μ : Fin 4) (s : F1)
    (hs : ∀ x, S.ef x ∉ ΩD → s μ x = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ s = s μ := by
  funext x
  rw [Finset.sum_apply]
  simp only [hprojL_apply, h2D, ← Finset.sum_smul]
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Complex.ofReal_sum, hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
  · rw [hs x hx, smul_zero]

end HProj

section Fam

variable [NeZero N] {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}

/-- **The sum over the four directions** of families with the same constants. -/
theorem FamX.sum4 {B : ℝ} {p : ℤ} {δ : ℝ} {A : Fin 4 → Quad S N → E₁ →L[ℂ] E₂}
    (h : ∀ μ, FamX hD RW G 𝔔 κ₁ κ₂ B p δ P (A μ)) :
    FamX hD RW G 𝔔 κ₁ κ₂ (4 * B) p δ P (fun Φ => ∑ μ, A μ Φ) := by
  have h4 := (((h 0).add (h 1)).add (h 2)).add (h 3)
  refine h4.congr (by ring) rfl rfl fun Φ _ => ?_
  rw [Fin.sum_univ_four]

/-- **The sum over the four directions** of families with the same constants: the walks and the terms of the
four families joined. -/
theorem FamE.sum4 {B : ℝ} {p : ℤ} {δ : ℝ} {A : Fin 4 → Quad S N → E₁ →L[ℂ] E₂} {I : Fin 4 → Type}
    {ω : ∀ μ, I μ → RWalk hD RW} {K : ∀ μ, I μ → Quad S N → E₁ →L[ℂ] E₂}
    (h : ∀ μ, FamE hD RW G 𝔔 κ₁ κ₂ B p δ P (ω μ) (K μ) (A μ)) :
    FamE hD RW G 𝔔 κ₁ κ₂ (4 * B) p δ P (Sum.elim (Sum.elim (Sum.elim (ω 0) (ω 1)) (ω 2)) (ω 3))
      (Sum.elim (Sum.elim (Sum.elim (K 0) (K 1)) (K 2)) (K 3)) (fun Φ => ∑ μ, A μ Φ) := by
  have h4 := (((h 0).add (h 1)).add (h 2)).add (h 3)
  refine h4.congr (by ring) rfl rfl fun Φ _ => ?_
  rw [Fin.sum_univ_four]

/-- **The family of `𝔡`**: `A - 𝒞(P(𝒮A))`, `A = Σ_μT_μH_μ`, from sources to sources in divergence form with the
exponent `0` and the rate `δ/16`. -/
theorem dfrak_family (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    {Bt BH BS BP BC : ℝ} {T : Fin 4 → Quad S N → F0 →L[ℂ] E3} {H : Fin 4 → Quad S N → F1 →L[ℂ] F0}
    {Sop : Quad S N → E3 →L[ℂ] F0} {Pop : Quad S N → F0 →L[ℂ] F0} {Cop : Quad S N → F0 →L[ℂ] E3}
    {IT IH : Fin 4 → Type} {ωT : ∀ μ, IT μ → RWalk hD RW} {KT : ∀ μ, IT μ → Quad S N → F0 →L[ℂ] E3}
    {ωH : ∀ μ, IH μ → RWalk hD RW} {KH : ∀ μ, IH μ → Quad S N → F1 →L[ℂ] F0}
    {IS IP IC : Type} {ωS : IS → RWalk hD RW} {KS : IS → Quad S N → E3 →L[ℂ] F0}
    {ωP : IP → RWalk hD RW} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    {ωC : IC → RWalk hD RW} {KC : IC → Quad S N → F0 →L[ℂ] E3}
    (hT : ∀ μ, FamE hD RW G 𝔔 sourceKind (divKind β) Bt 0 δ P (ωT μ) (KT μ) (T μ))
    (hH : ∀ μ, FamE hD RW G 𝔔 sourceKind1 sourceKind BH 0 δ P (ωH μ) (KH μ) (H μ))
    (hS : FamE hD RW G 𝔔 (divKind β) sourceKind BS 1 δ P ωS KS Sop)
    (hPf : FamE hD RW G 𝔔 sourceKind (fieldKind β) BP (-1) δ P ωP KP Pop)
    (hC : FamE hD RW G 𝔔 (fieldKind β) (divKind β) BC 0 δ P ωC KC Cop) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let BA := 4 * (c 0 * Bt * BH)
    let Bd := BA + c 3 * BC * ((c 2 * S.L) * BP * (c 1 * BS * BA))
    -- the family: `A = Σ_μT_μH_μ` and the negatives of `𝒞P𝒮A`
    let ωA1 := fun μ => prodW (ωT μ) (ωH μ)
    let KA1 := fun μ => prodK (ω := ωT μ) (ω' := ωH μ) (KT μ) (KH μ)
    let ωA := Sum.elim (Sum.elim (Sum.elim (ωA1 0) (ωA1 1)) (ωA1 2)) (ωA1 3)
    let KA := Sum.elim (Sum.elim (Sum.elim (KA1 0) (KA1 1)) (KA1 2)) (KA1 3)
    let ωd := Sum.elim ωA (prodW ωC (prodW ωP (prodW ωS ωA)))
    let Kd := Sum.elim KA (fun ι Φ => -(prodK (ω := ωC) (ω' := prodW ωP (prodW ωS ωA)) KC
      (prodK (ω := ωP) (ω' := prodW ωS ωA) KP (prodK (ω := ωS) (ω' := ωA) KS KA)) ι Φ))
    FamE hD RW G 𝔔 sourceKind1 (divKind β) Bd 0 (δ / 16) P ωd Kd
      (fun Φ => (∑ μ, (T μ Φ).comp (H μ Φ)) - (Cop Φ).comp ((Pop Φ).comp ((Sop Φ).comp (∑ μ, (T μ Φ).comp (H μ Φ))))) := by
  intro c BA Bd ωA1 KA1 ωA KA ωd Kd
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have r0 := hr 0 (by norm_num)
  have r1 := hr 1 (by norm_num)
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  simp only [pow_zero, div_one] at r0
  have hl0 : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hz : ∀ d : ℝ, 0 ≤ d → 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ d * RM := fun d hd => by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg hd (Nat.cast_nonneg _)
  have h1 : ∀ d : ℝ, 8 * Real.log S.L ≤ d * RM → 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ d * RM := fun d hd => by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith
  -- `A = Σ_μ T_μH_μ`
  have fA : ∀ μ, FamE hD RW G 𝔔 sourceKind1 (divKind β) (c 0 * Bt * BH) 0 (δ / 2) P (ωA1 μ) (KA1 μ)
      (fun Φ => (T μ Φ).comp (H μ Φ)) := fun μ =>
    ((hT μ).prod hsep (hH μ) sk1 sk dk hδ r0.1 (hz δ hδ.le) hP).congr
      (by simp only [c, pow_zero, div_one, Int.natAbs_zero, mul_one]) (by norm_num) rfl
      fun _ _ => rfl
  have fA4 := FamE.sum4 fA
  -- `𝒮A`
  have hδ2 : 0 < δ / 2 := by positivity
  have fSA := ((hS.mono_rate dk.nonneg (half_le_self hδ.le)).prod hsep fA4 sk1 dk sk hδ2
    (by simpa using r1.1) (hz _ hδ2.le) hP).congr
      (show _ = c 1 * BS * BA by simp only [c, BA, pow_one, Int.natAbs_zero, pow_zero, mul_one])
      (show (1 : ℤ) + 0 = 1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring) fun _ _ => rfl
  -- `P𝒮A`
  have hδ4 : 0 < δ / 4 := by positivity
  have e4 : δ / 2 ^ 2 = δ / 4 := by norm_num
  have fPSA := ((hPf.mono_rate sk.nonneg (by linarith : δ / 4 ≤ δ)).prod hsep fSA sk1 sk fk hδ4
    (by rw [← e4]; exact r2.1) (h1 _ (by rw [← e4]; exact r2.2)) hP).congr
      (show _ = (c 2 * S.L) * BP * (c 1 * BS * BA) by
        simp only [c, Int.natAbs_one, pow_one, e4]; ring)
      (show (-1 : ℤ) + 1 = 0 by norm_num) (show δ / 4 / 2 = δ / 8 by ring) fun _ _ => rfl
  -- `𝒞P𝒮A`
  have hδ8 : 0 < δ / 8 := by positivity
  have e8 : δ / 2 ^ 3 = δ / 8 := by norm_num
  have fCPSA := ((hC.mono_rate fk.nonneg (by linarith : δ / 8 ≤ δ)).prod hsep fPSA sk1 fk dk hδ8
    (by rw [← e8]; exact r3.1) (hz _ hδ8.le) hP).congr
      (show _ = c 3 * BC * ((c 2 * S.L) * BP * (c 1 * BS * BA)) by
        simp only [c, Int.natAbs_zero, pow_zero, mul_one, e8])
      (show (0 : ℤ) + 0 = 0 by norm_num) (show δ / 8 / 2 = δ / 16 by ring) fun _ _ => rfl
  have hact : ∀ u (g : E3), (divKind (N := N) (S := S) β).act u (-g) = -(divKind (N := N) (S := S) β).act u g :=
    fun u g => by
      have h := divKind_act_smul (N := N) (S := S) β u (-1) g
      simpa using h
  have fN := FamE.neg dk hact fCPSA
  have fA16 := fA4.mono_rate sk1.nonneg (by linarith : δ / 16 ≤ δ / 2)
  refine (fA16.add fN).congr (by simp only [BA, Bd]) rfl rfl fun Φ _ => ?_
  simp only [sub_eq_add_neg]

/-- **The family of `G𝒫^T = G - G_f∘𝔡`**: the union of the family of `G` and the negated products of the family of
`𝔰 ↦ Gf_𝔰` with that of `𝔡`. -/
theorem gpt_family (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    {BG BF Bd : ℝ} {Gop : Quad S N → F1 →L[ℂ] F1} {Fop : Quad S N → E3 →L[ℂ] F1} {dop : Quad S N → F1 →L[ℂ] E3}
    {IG IFF Idd : Type} {ωG : IG → RWalk hD RW} {KG : IG → Quad S N → F1 →L[ℂ] F1}
    {ωF : IFF → RWalk hD RW} {KF : IFF → Quad S N → E3 →L[ℂ] F1} {ωd : Idd → RWalk hD RW}
    {Kd : Idd → Quad S N → F1 →L[ℂ] E3}
    (hG : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BG 1 δ P ωG KG Gop)
    (hF : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) BF 1 δ P ωF KF Fop)
    (hd : FamE hD RW G 𝔔 sourceKind1 (divKind β) Bd 0 δ P ωd Kd dop) :
    FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β)
      (BG + (S.toContSeq).c1 (1 / 4) δ * countN2 S.L RW * BF * Bd) 1 (δ / 2) P (Sum.elim ωG (prodW ωF ωd))
      (Sum.elim KG (fun ι Φ => -(prodK (ω := ωF) (ω' := ωd) KF Kd ι Φ)))
      (fun Φ => Gop Φ - (Fop Φ).comp (dop Φ)) := by
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have hz : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ * RM := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  have fp := (hF.prod hsep hd sk1 dk fk1 hδ hr1 hz hP).congr
    (show _ = (S.toContSeq).c1 (1 / 4) δ * countN2 S.L RW * BF * Bd by
      simp only [Int.natAbs_zero, pow_zero, mul_one])
    (show (1 : ℤ) + 0 = 1 by norm_num) rfl fun _ _ => rfl
  have hact : ∀ u (g : F1), (fieldKind1 (N := N) (S := S) β).act u (-g) =
      -(fieldKind1 (N := N) (S := S) β).act u g := fun u g => by
    funext μ x
    show Ad (u x) (-(g μ x)) = -(Ad (u x) (g μ x))
    simp [Ad]
  have fN := FamE.neg fk1 hact fp
  refine ((hG.mono_rate sk1.nonneg (half_le_self hδ.le)).add fN).congr rfl rfl rfl fun Φ _ => ?_
  simp only [sub_eq_add_neg]

end Fam

end WalkFamilies
end CoreLean

end
