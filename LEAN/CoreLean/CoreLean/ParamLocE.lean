module

public import CoreLean.NearDerivComp
public import CoreLean.WalkExpansionParameters
public import CoreLean.ParamLocD

@[expose] public section

/-!
# `prop:parameter-field`(iv): the walks and the operators with parameters on a component

A set `C` splits `Y` if every enlarged cube `□̃^{r+9} ⊆ Y` of the walks lies in `C` or is disjoint from it. Then the set
`X(ω)` of every walk in `Y` lies in `C` or is disjoint from it (`walk_side`: consecutive cubes of a walk intersect).
A term of a family of walk terms with values vanishing outside its first cube is block-diagonal with respect to `C`
(`opTerm_formP`), and so is the operator with parameters (`opParam_formP`); its `C`-block depends on the quadruple on
`C` and on the parameters of the cells which meet `C` only (`opParam_congr_C`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

/-- Propagation of a predicate along a chain of good elements. -/
theorem chain_prop {α : Type*} {R : α → α → Prop} {good P : α → Prop}
    (hcarry : ∀ a b, good a → good b → R a b → P a → P b) :
    ∀ (l : List α) (a : α), List.IsChain R (a :: l) → (∀ c ∈ a :: l, good c) → P a → ∀ c ∈ a :: l, P c
  | [], a, _, _, hP, c, hc => by
      rw [List.mem_singleton] at hc
      exact hc ▸ hP
  | b :: t, a, h, hg, hP, c, hc => by
      rw [List.isChain_cons] at h
      have hab : R a b := h.1 b (by simp)
      have hPb := hcarry a b (hg a (by simp)) (hg b (by simp)) hab hP
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact hP
      · exact chain_prop hcarry t b h.2 (fun c hc => hg c (List.mem_cons_of_mem _ hc)) hPb c hc'

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- `C` splits `Y`: every enlarged cube of the walks in `Y` lies in `C` or is disjoint from it. -/
def SplitBy (Y Cs : Set Fine) : Prop :=
  ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → ∀ r ≤ RW, enl q (r + 9) ⊆ Y →
    enl q (r + 9) ⊆ Cs ∨ Disjoint (enl q (r + 9)) Cs

omit [NeZero N] in
theorem enl_sub_X (ω : RWalk hD RW) {c : Cube S hM hR × ℕ} (hc : c ∈ ω.cubes) : enl c.1 (c.2 + 9) ⊆ ω.X :=
  fun x hx => Set.mem_biUnion (s := {c | c ∈ ω.cubes}) (t := fun c => enl c.1 (c.2 + 9)) hc hx

omit [NeZero N] in
/-- **A walk in `Y` lies in `C` or is disjoint from it.** -/
theorem walk_side {Y Cs : Set Fine} (hsplit : SplitBy (hD := hD) (RW := RW) Y Cs) (ω : RWalk hD RW)
    (hX : ω.X ⊆ Y) : ω.X ⊆ Cs ∨ Disjoint ω.X Cs := by
  let good (c : Cube S hM hR × ℕ) : Prop :=
    (toDomainsDirichlet S hM hR hD).InD c.1 ∧ c.2 ≤ RW ∧ enl c.1 (c.2 + 9) ⊆ Y
  have hgood : ∀ c ∈ ω.cubes, good c := fun c hc => ⟨(ω.mem c hc).1, (ω.mem c hc).2, (enl_sub_X ω hc).trans hX⟩
  have hside : ∀ c, good c → enl c.1 (c.2 + 9) ⊆ Cs ∨ Disjoint (enl c.1 (c.2 + 9)) Cs :=
    fun c hc => hsplit c.1 hc.1 c.2 hc.2.1 hc.2.2
  have h49 : ∀ c : Cube S hM hR × ℕ, enl c.1 (c.2 + 4) ⊆ enl c.1 (c.2 + 9) := fun c => enl_mono c.1 (by omega)
  obtain ⟨a, l, hl⟩ : ∃ a l, ω.cubes = a :: l := List.exists_cons_of_ne_nil ω.ne
  have hch : List.IsChain (fun a b : Cube S hM hR × ℕ => (enl a.1 (a.2 + 4) ∩ enl b.1 (b.2 + 4)).Nonempty)
      (a :: l) := hl ▸ ω.chain
  have hg : ∀ c ∈ a :: l, good c := fun c hc => hgood c (hl ▸ hc)
  have hXeq : ω.X = ⋃ c ∈ a :: l, enl c.1 (c.2 + 9) := by
    show (⋃ c ∈ ω.cubes, enl c.1 (c.2 + 9)) = _
    rw [hl]
  rcases hside a (hg a (by simp)) with hin | hout
  · left
    have hall := chain_prop (good := good) (P := fun c : Cube S hM hR × ℕ => enl c.1 (c.2 + 9) ⊆ Cs)
      (fun a b ga gb hab hPa => by
        obtain ⟨z, hza, hzb⟩ := hab
        rcases hside b gb with h | h
        · exact h
        · exact absurd (hPa (h49 a hza)) (Set.disjoint_left.1 h (h49 b hzb)))
      l a hch hg hin
    rw [hXeq]
    exact Set.iUnion₂_subset fun c hc => hall c hc
  · right
    have hall := chain_prop (good := good) (P := fun c : Cube S hM hR × ℕ => Disjoint (enl c.1 (c.2 + 9)) Cs)
      (fun a b ga gb hab hPa => by
        obtain ⟨z, hza, hzb⟩ := hab
        rcases hside b gb with h | h
        · exact absurd (h (h49 b hzb)) (Set.disjoint_left.1 hPa (h49 a hza))
        · exact h)
      l a hch hg hout
    rw [hXeq]
    exact Set.disjoint_iUnion₂_left.2 fun c hc => hall c hc

/-- `formP` as a continuous linear map. -/
def formPL (C : Set Torus) : F1 →L[ℂ] F1 :=
  LinearMap.toContinuousLinearMap
    { toFun := formP C
      map_add' := fun A B => formP_add C A B
      map_smul' := fun c A => by funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, h] }

theorem formPL_apply (C : Set Torus) (A : F1) : formPL (N := N) C A = formP C A := rfl

/-- **A term of a family with values vanishing off its first cube is block-diagonal** with respect to `C`. -/
theorem opTerm_formP {G : GaugeGroup N} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {κ₁ : ObjKind (S := S) E₁} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {β B δ : ℝ} {p : ℤ}
    {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] F1}
    (hF : IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 B p δ ω b K)
    (hV0 : ∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) (C : Set Torus) (π : E₁ →L[ℂ] E₁)
    (hπin : ∀ X f, X ⊆ S.ef ⁻¹' C → κ₁.rest X (π f) = κ₁.rest X f)
    (hπout : ∀ X f, Disjoint X (S.ef ⁻¹' C) → κ₁.rest X (π f) = 0) (ι : I) (Φ : Quad S N)
    (hadm : Admissible hD RW 𝔔 (ω ι).X Φ) (hside : (ω ι).X ⊆ S.ef ⁻¹' C ∨ Disjoint (ω ι).X (S.ef ⁻¹' C))
    (f : E₁) : formP C (K ι Φ f) = K ι Φ (π f) := by
  have hfirst : enl (ω ι).first.1 0 ⊆ (ω ι).X :=
    (enl_mono _ (Nat.zero_le _)).trans (enl_sub_X (ω ι) (List.head_mem (ω ι).ne))
  have hlast : enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ (ω ι).X :=
    (enl_mono _ (by omega)).trans (enl_sub_X (ω ι) (List.getLast_mem (ω ι).ne))
  have hr1 := hF.reads_last ι Φ hadm f
  have hr2 := hF.reads_last ι Φ hadm (π f)
  rcases hside with hin | hout
  · have e1 : formP C (K ι Φ f) = K ι Φ f := by
      funext μ x
      by_cases h : S.ef x ∈ C
      · simp only [formP, h, ite_true]
      · simp only [formP, h, ite_false]
        exact (hV0 ι Φ f μ x fun hx => h (hin (hfirst hx))).symm
    rw [e1, hr1, hr2, hπin _ _ (hlast.trans hin)]
  · have e1 : formP C (K ι Φ f) = 0 := by
      funext μ x
      by_cases h : S.ef x ∈ C
      · simp only [formP, h, ite_true, Pi.zero_apply]
        exact hV0 ι Φ f μ x fun hx => Set.disjoint_left.1 hout (hfirst hx) h
      · simp only [formP, h, ite_false, Pi.zero_apply]
    rw [e1, hr2, hπout _ _ (Set.disjoint_of_subset_left hlast hout), map_zero]

/-- **The operator with parameters is block-diagonal** with respect to `C` where its series converges. -/
theorem opParam_formP {G : GaugeGroup N} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {κ₁ : ObjKind (S := S) E₁} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {β B δ : ℝ} {p : ℤ}
    {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] F1}
    (hF : IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 B p δ ω b K)
    (hV0 : ∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) (C : Set Torus) (π : E₁ →L[ℂ] E₁)
    (hπin : ∀ X f, X ⊆ S.ef ⁻¹' C → κ₁.rest X (π f) = κ₁.rest X f)
    (hπout : ∀ X f, Disjoint X (S.ef ⁻¹' C) → κ₁.rest X (π f) = 0) (m n : ℕ) (Yc : Set Torus) (s : Torus → ℂ)
    (Φ : Quad S N)
    (hdef : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 →
      Admissible hD RW 𝔔 (ω ι).X Φ ∧ ((ω ι).X ⊆ S.ef ⁻¹' C ∨ Disjoint (ω ι).X (S.ef ⁻¹' C)))
    (f : E₁) (hsum : Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f) :
    formP C (opParam m n Yc ω K s Φ f) = opParam m n Yc ω K s Φ (π f) := by
  unfold opParam
  rw [← formPL_apply, (formPL C).map_tsum hsum]
  congr 1
  funext ι
  by_cases hw : walkParam m n Yc s (ω ι) = 0
  · simp [hw]
  · rw [map_smul, formPL_apply, opTerm_formP hF hV0 C π hπin hπout ι Φ (hdef ι hw).1 (hdef ι hw).2 f]

omit [NeZero N] in
/-- The parameter of a walk in `C` reads the parameters of the cells which meet `C` only. -/
theorem walkParam_congr_C {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {s s' : Torus → ℂ}
    {C : Set Torus} (hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → s c = s' c)
    (ω : RWalk hD RW) (hin : ω.X ⊆ S.ef ⁻¹' C) : walkParam m n Yc s ω = walkParam m n Yc s' ω := by
  rw [walkParam_eq_prod hmn, walkParam_eq_prod hmn]
  refine Finset.prod_congr rfl fun c hc => ?_
  obtain ⟨hcP, x, hx, hxc⟩ := (Set.Finite.mem_toFinset _).1 hc
  exact hs c hcP ⟨x, hin hx, hxc⟩

/-- **The `C`-block of the operator with parameters** depends on the quadruple on `C` and on the parameters of the cells
which meet `C` only. -/
theorem opParam_congr_C {G : GaugeGroup N} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {κ₁ : ObjKind (S := S) E₁} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {β B δ : ℝ} {p : ℤ}
    {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] F1}
    (hF : IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 B p δ ω b K) (C : Set Torus) (π : E₁ →L[ℂ] E₁)
    (hπout : ∀ X f, Disjoint X (S.ef ⁻¹' C) → κ₁.rest X (π f) = 0) {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)
    {Yc : Set Torus} {Y : Set Fine} (hsplit : SplitBy (hD := hD) (RW := RW) Y (S.ef ⁻¹' C))
    {s s' : Torus → ℂ} (hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → s c = s' c)
    {Φ Φ' : Quad S N} (hΦ : Φ.EqOn Φ' (S.ef ⁻¹' C))
    (hdef : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ Y ∧ Admissible hD RW 𝔔 (ω ι).X Φ)
    (hdef' : ∀ ι, walkParam m n Yc s' (ω ι) ≠ 0 → (ω ι).X ⊆ Y ∧ Admissible hD RW 𝔔 (ω ι).X Φ')
    (f : E₁) : opParam m n Yc ω K s Φ (π f) = opParam m n Yc ω K s' Φ' (π f) := by
  unfold opParam
  congr 1
  funext ι
  have hlast : enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ (ω ι).X :=
    (enl_mono _ (by omega)).trans (enl_sub_X (ω ι) (List.getLast_mem (ω ι).ne))
  have hzero : ∀ Ψ, Admissible hD RW 𝔔 (ω ι).X Ψ → Disjoint (ω ι).X (S.ef ⁻¹' C) → K ι Ψ (π f) = 0 :=
    fun Ψ hΨ hout => by
      rw [hF.reads_last ι Ψ hΨ (π f), hπout _ _ (Set.disjoint_of_subset_left hlast hout), map_zero]
  by_cases h1 : walkParam m n Yc s (ω ι) = 0
  · by_cases h2 : walkParam m n Yc s' (ω ι) = 0
    · rw [h1, h2, zero_smul, zero_smul]
    · obtain ⟨hY, hadm⟩ := hdef' ι h2
      rcases walk_side hsplit (ω ι) hY with hin | hout
      · exact absurd ((walkParam_congr_C hmn hs (ω ι) hin).symm.trans h1) h2
      · rw [h1, zero_smul, hzero Φ' hadm hout, smul_zero]
  · obtain ⟨hY, hadm⟩ := hdef ι h1
    rcases walk_side hsplit (ω ι) hY with hin | hout
    · rw [walkParam_congr_C hmn hs (ω ι) hin, hF.local_quad ι Φ Φ' (hΦ.mono hin)]
    · rw [hzero Φ hadm hout, smul_zero]
      by_cases h2 : walkParam m n Yc s' (ω ι) = 0
      · rw [h2, zero_smul]
      · rw [hzero Φ' (hdef' ι h2).2 hout, smul_zero]

end WalkFamilies
end CoreLean
