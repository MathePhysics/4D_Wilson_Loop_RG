module

public import CoreLean.UnitInverseIV5
public import CoreLean.BlockInverseIV
public import CoreLean.PresLieBase

@[expose] public section

/-!
# The operators of the family of `(x + Γ_S(𝐔, 0))^{-1}` are operators of data

The terms of the family of `lem:unit-inverse-walks`(iv) are products of the multiplications `h̄_□`, of the local
inverses `Γ_□(x)` (`gamU`, `gamOf`), and of the error operators (`errOp`) of the parametrix family `𝒜` (`termA`). Each
of these maps `𝔤^c`-valued data to `𝔤^c`-valued data when the terms of the family of `lem:unit-form-walks`(i) do:

* `presLie_hMul`, `presLie_restr`, `presLie_projD`, `presLie_add`, `presLie_sub`, `presLie_tsum` (a convergent series
  of operators of data, `𝔤^c` being closed), `presLie_zopU` (`X - πX ∈ 𝔤^c` for `X ∈ 𝔤^c`), `presLie_termA`,
  `presLie_FSqG`, `presLie_FAU`, `presLie_errOp`;
* `presLie_ringInverse`: the inverse of an invertible operator of data is one, since the `𝔤^c`-valued data form a
  subspace of finite dimension, which an injective linear map maps onto itself; hence `presLie_gamOf`, `presLie_gamU`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "E" => (LBond S → Mat)

include hG

omit [NeZero N] in
lemma presLie_add {T T' : E →L[ℂ] E} (hT : PresLie G T) (hT' : PresLie G T') : PresLie G (T + T') :=
  fun f hf c => (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).add_mem ((G.mem_lieCSubmodule hG).2 (hT f hf c))
    ((G.mem_lieCSubmodule hG).2 (hT' f hf c)))

omit [NeZero N] in
lemma presLie_sub {T T' : E →L[ℂ] E} (hT : PresLie G T) (hT' : PresLie G T') : PresLie G (T - T') :=
  fun f hf c => (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem ((G.mem_lieCSubmodule hG).2 (hT f hf c))
    ((G.mem_lieCSubmodule hG).2 (hT' f hf c)))

lemma presLie_hMul (h : LBond S → ℝ) : PresLie G (hMul (N := N) h) := fun f hf c => by
  rw [hMul_apply]
  exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hf c)))

lemma presLie_restr (T : Set (LBond S)) : PresLie G (restrBonds (N := N) T) := fun f hf c => by
  rw [restr_apply]
  split_ifs
  · exact hf c
  · exact (G.lieCSubmodule hG).zero_mem

lemma presLie_projD : PresLie G (projD hG S) := fun f _ c => by
  rw [projD_apply]
  exact proj_mem hG _

/-- An operator followed by `π` is an operator of data: its values lie in `𝔤^c`. -/
lemma presLie_of_projD {T : E →L[ℂ] E} (hT : (projD hG S).comp T = T) : PresLie G T := fun f _ c => by
  rw [← hT, ContinuousLinearMap.comp_apply, projD_apply]
  exact proj_mem hG _

omit [NeZero N] in
/-- **A convergent series of operators of data is an operator of data** (and a divergent one is `0`). -/
lemma presLie_tsum {ι : Type*} (K : ι → E →L[ℂ] E) (hK : ∀ i, PresLie G (K i)) : PresLie G (∑' i, K i) :=
  fun f hf c => by
  by_cases hs : Summable K
  · have h := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E f)).mapL
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c)
    have hclosed : IsClosed ((G.lieCSubmodule hG : Set Mat)) := Submodule.isClosed_of_finiteDimensional _
    rw [← GaugeGroup.mem_lieCSubmodule hG]
    refine hclosed.mem_of_tendsto h (Filter.Eventually.of_forall fun u => ?_)
    refine (G.lieCSubmodule hG).sum_mem fun i _ => ?_
    exact (GaugeGroup.mem_lieCSubmodule hG).2 (hK i f hf c)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact (G.lieCSubmodule hG).zero_mem

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

lemma presLie_zopU (Sbs : Set (LBond S)) (q : Cube S hM hR) : PresLie G (zopU hG hD Sbs q) := fun f hf c => by
  show ((hWDir S hM hR hD q (cm c) ^ 2 : ℝ) : ℂ) • shiftU hG Sbs c (f c) ∈ G.lieC
  refine (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 ?_))
  unfold shiftU
  split_ifs
  · rw [RelativeAverage.piProj_self hG (hf c), sub_self]
    exact (G.lieCSubmodule hG).zero_mem
  · rw [sub_zero]; exact hf c

lemma presLie_termA {I : Type} {K : I → Quad S N → E →L[ℂ] E} (hK : ∀ ι Φ, PresLie G (K ι Φ))
    (Sbs : Set (LBond S)) : ∀ i Φ, PresLie G (termA hG hD K Sbs i Φ) := by
  rintro (ι | q) Φ
  · exact presLie_comp presLie_id (presLie_comp (hK ι Φ) (presLie_projD hG))
  · exact presLie_zopU hG hD Sbs q.1

lemma presLie_FSqG (Sq : Set (LBond S)) {Γs : E →L[ℂ] E} (hΓs : PresLie G Γs) (x : ℝ) :
    PresLie G (FSqG hG Sq Γs x) :=
  presLie_comp (presLie_restr hG Sq) (presLie_comp (presLie_add hG (presLie_comp hΓs (presLie_projD hG))
    (presLie_add hG (presLie_smul hG presLie_id _) (presLie_sub hG presLie_id (presLie_projD hG))))
    (presLie_restr hG Sq))

lemma presLie_FAU {I : Type} {K : I → Quad S N → E →L[ℂ] E} (hK : ∀ ι Φ, PresLie G (K ι Φ))
    (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S)) (x : ℝ)
    (q : Cube S hM hR) (Φ : Quad S N) : PresLie G (FAU hG hD K ω KΓ Sbs T x q Φ) :=
  presLie_add hG (presLie_FSqG hG _ (presLie_tsum hG (fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    fun ι => hK ι.1 Φ) x)
    (presLie_smul hG (presLie_restr hG _) _)

omit [NeZero N] in
/-- **The inverse of an invertible operator of data is an operator of data.** -/
lemma presLie_ringInverse {A : E →L[ℂ] E} (hA : PresLie G A) : PresLie G (Ring.inverse A) := by
  by_cases hu : IsUnit A
  · set V : Submodule ℂ E := Submodule.pi Set.univ fun _ => G.lieCSubmodule hG
    have hV : ∀ f : E, f ∈ V ↔ ∀ c, f c ∈ G.lieC := fun f => by
      simp only [V, Submodule.mem_pi, Set.mem_univ, true_implies, GaugeGroup.mem_lieCSubmodule]
    have hAV : ∀ f ∈ V, A f ∈ V := fun f hf => (hV _).2 (hA f ((hV f).1 hf))
    set Ar : V →ₗ[ℂ] V := (A : E →ₗ[ℂ] E).restrict hAV
    obtain ⟨B, hB⟩ := hu.exists_left_inv
    have hAi : Function.Injective A := fun u v h => by
      have h2 := congrArg B h
      change (B * A) u = (B * A) v at h2
      rw [hB] at h2
      exact h2
    have hinj : Function.Injective Ar := fun u v huv => Subtype.ext (hAi (congrArg Subtype.val huv))
    have hsurj := LinearMap.injective_iff_surjective.1 hinj
    intro f hf c
    obtain ⟨u, hu'⟩ := hsurj ⟨f, (hV f).2 hf⟩
    have hAu : A (u : E) = f := congrArg Subtype.val hu'
    have : Ring.inverse A f = u := by
      rw [← hAu]
      change (Ring.inverse A * A) (u : E) = u
      rw [Ring.inverse_mul_cancel A hu]
      rfl
    rw [this]
    exact (hV _).1 u.2 c
  · rw [Ring.inverse_non_unit A hu]
    intro f _ c
    exact (G.lieCSubmodule hG).zero_mem

lemma presLie_compRestr (T : Set (LBond S)) : PresLie G (compRestr (N := N) T) :=
  presLie_sub hG presLie_id (presLie_restr hG T)

lemma presLie_gamOf (T : Set (LBond S)) {F : E →L[ℂ] E} (hF : PresLie G F) : PresLie G (gamOf T F) :=
  presLie_sub hG (presLie_ringInverse hG (presLie_add hG hF (presLie_compRestr hG T))) (presLie_compRestr hG T)

lemma presLie_gamU (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (r : ℕ) (T : Cube S hM hR → Set (LBond S))
    {F : Cube S hM hR → Quad S N → E →L[ℂ] E} (hF : ∀ q Φ, PresLie G (F q Φ)) (q : Cube S hM hR) (Φ : Quad S N) :
    PresLie G (gamU (hD := hD) (RW := RW) 𝔔 r T F q Φ) := by
  unfold gamU
  split_ifs
  · exact presLie_gamOf hG (T q) (hF q Φ)
  · intro f _ c
    exact (G.lieCSubmodule hG).zero_mem

lemma presLie_errOp {Aop : E →L[ℂ] E} (hA : PresLie G Aop) (h : LBond S → ℝ) (T : Set (LBond S)) (kind : Bool) :
    PresLie G (errOp Aop h T kind) := by
  unfold errOp
  split_ifs
  · exact presLie_neg hG (presLie_comp (presLie_hMul hG h) (presLie_comp (presLie_restr hG T)
      (presLie_comp hA (presLie_restr hG T))))
  · exact presLie_neg hG (presLie_sub hG (presLie_comp hA (presLie_hMul hG h))
      (presLie_comp (presLie_hMul hG h) hA))

end WalkFamilies
end CoreLean
