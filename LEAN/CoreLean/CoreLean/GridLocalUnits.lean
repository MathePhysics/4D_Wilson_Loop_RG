module

public import CoreLean.DivergenceFactorCut
public import CoreLean.GridScalarFam
public import CoreLean.GridSupQ

@[expose] public section

/-! # The families of one cube under grid maps (`lem:local-units`(ii))

`famTransport_one`: a family indexed by the cubes of `𝒟`, with the walks `(□)`, is carried by a grid map as soon as its
terms at cubes with `CubeOK` are carried (`eq:walk-locality` for the terms of one cube). The terms of `lem:local-units`(ii)
on functions and forms: `D_𝐔h²_□`, `D^*_𝐔h²_□`, `Q'h²_□`, `Q'^*h²_□`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ}

/-- **The transport of `1`-forms** on `Y`, the component of the direction `μ` to that of `σ(μ)`. -/
def GridMap.transportF1 {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    (Y : Set (Site (SequenceAverages.N0 T))) (A : Form1 N (SequenceAverages.N0 T)) : Form1 N (SequenceAverages.N0 T') :=
  fun μ => τ.transportL Y (A (τ.σ.symm μ))

lemma GridMap.transportF1_apply {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    (Y : Set (Site (SequenceAverages.N0 T))) (A : Form1 N (SequenceAverages.N0 T)) (μ : Fin 4) :
    τ.transportF1 Y A (τ.σ μ) = τ.transportL Y (A μ) :=
  congrArg (fun ν => τ.transportL Y (A ν)) (τ.σ.symm_apply_apply μ)

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- The walk `(□)` of a cube of `𝒟`. -/
abbrev ω1 (RW : ℕ) (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) : RWalk G.hD RW :=
  walk1 G.hD RW q.1 q.2 0 (Nat.zero_le _)

/-- The walk `(□')` of a cube of `𝒟'`. -/
abbrev ω1' (RW : ℕ) (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) :
    RWalk G.hD' RW :=
  walk1 G.hD' RW q.1 q.2 0 (Nat.zero_le _)

lemma ω1_X (RW : ℕ) (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) :
    (G.ω1 RW q).X = enl q.1 9 := by
  unfold RWalk.X
  simp [ω1, walk1]

lemma ω1'_X (RW : ℕ) (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) :
    (G.ω1' RW q).X = enl q.1 9 := by
  unfold RWalk.X
  simp [ω1', walk1]

/-- The walk `(□, r)` of a cube of `𝒟`. -/
abbrev ω1r (RW r : ℕ) (hr : r ≤ RW) (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) :
    RWalk G.hD RW :=
  walk1 G.hD RW q.1 q.2 r hr

/-- The walk `(□', r)` of a cube of `𝒟'`. -/
abbrev ω1r' (RW r : ℕ) (hr : r ≤ RW)
    (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) : RWalk G.hD' RW :=
  walk1 G.hD' RW q.1 q.2 r hr

lemma ω1r_X (RW r : ℕ) (hr : r ≤ RW)
    (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) :
    (G.ω1r RW r hr q).X = enl q.1 (r + 9) := by
  unfold RWalk.X
  simp [ω1r, walk1]

lemma ω1r'_X (RW r : ℕ) (hr : r ≤ RW)
    (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) :
    (G.ω1r' RW r hr q).X = enl q.1 (r + 9) := by
  unfold RWalk.X
  simp [ω1r', walk1]

/-- **The enlarged image cube lies in `τ(X)`**: for a good cube with `□̃^a ⊆ X`, `a ≤ 19`. -/
lemma enl_img {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ} (ha : a ≤ 19) (h : enl c a ⊆ G.X) :
    enl (G.cm c) a ⊆ G.τ.map '' G.X := by
  intro y hy
  have hlev := G.good_level hc
  have hsm : 2 * (a + 1) * G.T.L ^ (G.T.mM + (c.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
    have := G.hsm40
    show 2 * (a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    have hPn : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    have h2 : 2 * (a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ 40 * G.S.L ^ (G.mw + (c.1 : ℕ)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨x, hx, rfl⟩ := G.τ.enl_image' G.hk G.hL rfl c (by omega) a h hsm hy
  exact ⟨x, h hx, rfl⟩

/-- **The enlarged cube lies in `X`**: for a good cube whose image has `(τ□)̃^a ⊆ τ(X)`, `a ≤ 19`. -/
lemma enl_pre {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ} (ha : a ≤ 19)
    (h' : enl (G.cm c) a ⊆ G.τ.map '' G.X) : enl c a ⊆ G.X := by
  intro z hz
  have hlev := G.good_level hc
  have href := hc.2 (refSite_mem_enl c 9)
  have hci := hc.2 (ciSite_mem_enl c 9)
  have hci' := G.τ.ciSite_cubeMap (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl c (by omega) href hci
  rw [mem_enl_iff_vma] at hz
  set P : ℤ := ((G.T.L ^ (G.T.mM + (c.1 : ℕ)) : ℕ) : ℤ) with hP
  have hPn : P ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
    simp only [hP]
    show ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) ≤ _
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hP' : ((G.T'.L ^ (G.T'.mM + ((G.cm c).1 : ℕ)) : ℕ) : ℤ) = P := by
    simp only [hP]
    show ((G.S'.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ)
    rw [G.hL]
  have hN' : 40 * P < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : (40 * G.S.L ^ (G.mw + G.n) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast this
    push_cast at h hPn ⊢
    omega
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  set A : ℤ := ((a + 1 : ℕ) : ℤ) * P with hA
  have hA20 : A ≤ 20 * P := by
    rw [hA]
    have : ((a + 1 : ℕ) : ℤ) ≤ 20 := by exact_mod_cast (show a + 1 ≤ 20 by omega)
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  rw [ofs_vma (ciSite c) z]
  refine G.τ.box_pre hci (-A + 1) A (by omega) (by omega) (fun w hw => ?_) _
    fun ν => ⟨(hz ν).1, by have := (hz ν).2; omega⟩
  rw [← hci']
  refine h' ?_
  rw [mem_enl_iff_vma]
  intro ν
  have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    obtain ⟨h1, h2⟩ := hw i
    rcases abs_cases (w i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  rw [vma_ofs_sub _ w hs ν, hP', ← hA]
  obtain ⟨h1, h2⟩ := hw ν
  constructor <;> omega

lemma goodDr {RW r : ℕ} {hr : r ≤ RW}
    (q : {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} // (G.ω1r RW r hr q).X ⊆ G.X}) :
    G.Good q.1.1 :=
  ⟨q.1.2, fun x hx => (by rw [← G.ω1r_X RW r hr q.1]; exact q.2 : enl q.1.1 (r + 9) ⊆ G.X)
    (enl_mono q.1.1 (by omega) hx)⟩

lemma goodDr' {RW r : ℕ} {hr : r ≤ RW}
    (q : {q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} //
      (G.ω1r' RW r hr q).X ⊆ G.τ.map '' G.X}) : G.Good' q.1.1 :=
  ⟨q.1.2, fun x hx => (by rw [← G.ω1r'_X RW r hr q.1]; exact q.2 : enl q.1.1 (r + 9) ⊆ G.τ.map '' G.X)
    (enl_mono q.1.1 (by omega) hx)⟩

/-- **The bijection of the cubes whose walks of the radius `r ≤ 10` lie in the regions.** -/
def eDr (RW r : ℕ) (hr : r ≤ RW) (hr10 : r ≤ 10) :
    {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} // (G.ω1r RW r hr q).X ⊆ G.X} ≃
      {q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} //
        (G.ω1r' RW r hr q').X ⊆ G.τ.map '' G.X} where
  toFun q := ⟨⟨G.cm q.1.1, (G.cm_good (G.goodDr q)).1⟩, by
    rw [ω1r'_X]
    exact G.enl_img (G.goodDr q) (by omega) (by rw [← G.ω1r_X RW r hr q.1]; exact q.2)⟩
  invFun q' := ⟨⟨G.preC q'.1.1, (G.preC_spec (G.goodDr' q')).2.1⟩, by
    rw [ω1r_X]
    refine G.enl_pre (G.preC_spec (G.goodDr' q')).2 (by omega) ?_
    rw [(G.preC_spec (G.goodDr' q')).1, ← G.ω1r'_X RW r hr q'.1]
    exact q'.2⟩
  left_inv q := Subtype.ext (Subtype.ext (G.preC_cm (G.goodDr q)))
  right_inv q' := Subtype.ext (Subtype.ext (G.preC_spec (G.goodDr' q')).1)

/-- **`eq:walk-locality` for a family of one cube with walks of the radius `r ≤ 10`**, from the identity of its terms
at the cubes with `CubeOK`. -/
theorem famTransport_oner {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW r : ℕ)
    (hr : r ≤ RW) (hr10 : r ≤ 10)
    (K : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N → E₁ →L[ℂ] E₂)
    (K' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      E₁' →L[ℂ] E₂')
    (hK : ∀ q q', q'.1 = G.cm q.1 → ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      G.CubeOK Φ.U Φ'.U q.1 → ∀ f, K' q' Φ' (T₁ f) = T₂ (K q Φ f)) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW r hr) K (G.ω1r' RW r hr) K' := by
  refine ⟨G.eDr RW r hr hr10, fun ι => ⟨rfl, fun Φ Φ' _ hEq f => ?_⟩⟩
  have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
    have := G.hsm40
    show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    omega
  have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
    have := G.hsm40'
    show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    omega
  have hX : enl ι.1.1 9 ⊆ G.X := (G.goodDr ι).2
  have hωX : enl ι.1.1 9 ⊆ (G.ω1r RW r hr ι.1).X := by
    rw [ω1r_X]
    exact enl_mono _ (by omega)
  have hok : G.CubeOK Φ.U Φ'.U ι.1.1 := by
    refine G.cubeOK_of_region Φ.U Φ'.U ι.1.1 ι.1.2 hX (fun z hz μ hzμ => ?_)
      (hEq.2.imp id fun hg z hz => hg z (hωX hz))
    have hz1 := hωX hz
    have hz2 := hωX hzμ
    have hzX := ι.2 hz1
    have hzX' := ι.2 hz2
    have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
      (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
    rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
  exact hK ι.1 _ rfl Φ Φ' hok f

/-- **`eq:walk-locality` for a family of one cube**, from the identity of its terms at the cubes with `CubeOK`. -/
theorem famTransport_one {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)
    (K : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N → E₁ →L[ℂ] E₂)
    (K' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      E₁' →L[ℂ] E₂')
    (hK : ∀ q q', q'.1 = G.cm q.1 → ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      G.CubeOK Φ.U Φ'.U q.1 → ∀ f, K' q' Φ' (T₁ f) = T₂ (K q Φ f)) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW) K (G.ω1' RW) K' :=
  G.famTransport_oner T₁ T₂ 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) K K' hK

/-- `a₀` of the two sequences. -/
lemma a0_eq : ((SequenceAverages.a0 G.T' : ℝ) : ℂ) = ((SequenceAverages.a0 G.T : ℝ) : ℂ) := by
  have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  unfold SequenceAverages.a0
  rw [he]

/-- **`h²_□` under the transport on `X`.** -/
lemma h2_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hmulL (fun x => hWDir _ G.hM' G.hR' G.hD' (G.cm q) x ^ 2) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (hmulL (fun x => hWDir _ G.hM G.hR G.hD q x ^ 2) f) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  have hsq : ∀ {t : ℝ}, t ^ 2 ≠ 0 → t ≠ 0 := fun h h0 => h (by rw [h0]; ring)
  exact mul_transport G.τ _ _ (fun z hz => ⟨hs z (hsq hz), hs z (hsq hz), hs z (hsq hz)⟩)
    (fun y hy => hs' y (hsq hy))
    (fun z hz h1 => by rw [G.hmapH hq z hz (h1.imp hsq hsq)]) f

/-- The support of `h²_□f` lies in `□̃⁰`. -/
lemma h2_supp (q : Cube G.T G.hM G.hR) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (x : Site (SequenceAverages.N0 G.T)) (hx : hmulL (fun x => hWDir _ G.hM G.hR G.hD q x ^ 2) f x ≠ 0) :
    x ∈ enl q 0 := by
  refine hWDir_ne_enl G.hD q fun h0 => hx ?_
  show (((hWDir _ G.hM G.hR G.hD q x ^ 2 : ℝ)) : ℂ) • f x = 0
  rw [h0]
  simp

/-- The forward difference with the spacing `a` is `a⁻¹` times that with the spacing `1`. -/
lemma Dfw_eq (a : ℂ) {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    Dfw a U μ g = a⁻¹ • diffSel U (some (false, μ)) g := by
  funext x
  change a⁻¹ • (Ad (U μ x) (g (x + CoreLean.unit _ μ)) - g x) =
    a⁻¹ • ((1 : ℂ)⁻¹ • (Ad (U μ x) (g (x + CoreLean.unit _ μ)) - g x))
  rw [inv_one, one_smul]

/-- The backward difference with the spacing `a` is `a⁻¹` times that with the spacing `1`. -/
lemma Dbw_eq (a : ℂ) {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    Dbw a U μ g = a⁻¹ • diffSel U (some (true, μ)) g := by
  funext x
  change a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (g (x - CoreLean.unit _ μ)) - g x) =
    a⁻¹ • ((1 : ℂ)⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (g (x - CoreLean.unit _ μ)) - g x))
  rw [inv_one, one_smul]

end WGrid

/-- `y` is the shift of `b` by `-vma(b - y)`. -/
lemma ofs_neg_vma {m : ℕ} [NeZero m] (b y : Site m) : y = ofs b (fun i => -(b i - y i).valMinAbs) := by
  funext i
  show y i = b i + ((-(b i - y i).valMinAbs : ℤ) : ZMod m)
  rw [Int.cast_neg, ZMod.coe_valMinAbs]
  ring

/-- `D^*` with the spacing `a` as a sum of the backward differences with the spacing `1`. -/
lemma Ds1_eq (a : ℂ) {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) :
    Ds1 a U B = ∑ μ : Fin 4, a⁻¹ • diffSel U (some (true, μ)) (B μ) := by
  funext x
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun μ _ => congrFun (WGrid.Dbw_eq a U μ (B μ)) x

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- **`Q'^*R` commutes with the transport on `X`** on the functions which vanish outside the distance `L^{m_w+n}` of
the centre of a cube with `CubeOK`. -/
theorem Qsd_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ x, g x ≠ 0 → ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) :
    Qsd G.T' U' (G.τ.transportL G.X g) = G.τ.transportL G.X (Qsd G.T U g) := by
  have hqn := hq.2.2.1
  have h5 := G.P5_le_Rd hq
  have h3 := G.hρB3 _ hqn
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hnearX : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) →
      z ∈ G.X := fun z hz => by
    have := (G.box_of_near hq hz 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact hR0).1
    rwa [ofs_zero] at this
  -- the half block sides at the scales at most `j + 1` are at most `P = L^{m_w+j}`
  have hhalf : ∀ j, j ≤ (q.1 : ℕ) + 1 → (half G.S.L j : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    intro j hj
    have hodd := two_half_add_one G.S.L_odd j
    have h1 : G.S.L ^ j ≤ G.S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right G.S.Lpos hj
    have h2 : G.S.L ^ ((q.1 : ℕ) + 1) ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) :=
      Nat.pow_le_pow_right G.S.Lpos (by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; omega)
    exact_mod_cast (show half G.S.L j ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) by omega)
  funext y'
  by_cases hy : ∃ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) ∧ G.τ.map z = y'
  · obtain ⟨z, hz, rfl⟩ := hy
    have hzR : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun i => (hz i).trans (by omega)
    have hzX := hnearX z hzR
    rw [G.τ.transportL_map_mem _ hzX hzX]
    exact G.Qsd_near hq g hzR
  · -- off the images of the sites within `2P` both sides vanish
    have hL0 : Qsd G.T' U' (G.τ.transportL G.X g) y' = 0 := by
      rw [Qsd_apply]
      by_contra hne
      have hJ : G.τ.transportL G.X g (bc G.T'.toDomSeq y') ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
      have hex : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = bc G.T'.toDomSeq y' := by
        by_contra hn
        exact hJ (G.τ.transportL_nmem g hn)
      obtain ⟨x, ⟨hxX, -⟩, hxb⟩ := hex
      have hgx : g x ≠ 0 := by rwa [← hxb, G.τ.transportL_map_mem g hxX hxX] at hJ
      have hx1 := hg x hgx
      -- the scale of `y'` is at most `j + 1`
      have hsc : G.T'.toDomSeq.sc y' ≤ (q.1 : ℕ) + 1 := by
        rw [← sc_bc G.T'.toDomSeq y', ← hxb, G.sc_X hxX]
        exact G.sc_near_le hq fun i => (hx1 i).trans (by omega)
      have hodd' : 2 * half G.T'.L (G.T'.toDomSeq.sc y') + 1 = G.T'.L ^ (G.T'.toDomSeq.sc y') :=
        two_half_add_one G.T'.L_odd _
      have hh' : (half G.T'.L (G.T'.toDomSeq.sc y') : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
        show (half G.S'.L (G.T'.toDomSeq.sc y') : ℤ) ≤ _
        rw [G.hL]
        exact hhalf _ hsc
      have hhN : 2 * (half G.T'.L (G.T'.toDomSeq.sc y') : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
      have hw : ∀ i, |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
        rw [abs_neg]
        exact (abs_vma_cen_sub G.T'.L _ hodd' hhN y' i).trans hh'
      have hxw := G.near_ofs q hx1 (v := (fun i => -(bc G.T'.toDomSeq y' i - y' i).valMinAbs) ∘ G.τ.σ) (fun i => hw _)
        (by omega)
      have hxwX := hnearX _ fun i => (hxw i).trans (by omega)
      have hs : ∀ i, 2 * |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| < (SequenceAverages.N0 G.T : ℤ) :=
        fun i => by have := hw i; omega
      have hs' : ∀ i, 2 * |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| < (SequenceAverages.N0 G.T' : ℤ) :=
        fun i => by have := hw i; omega
      refine hy ⟨_, fun i => (hxw i).trans (by omega), ?_⟩
      rw [G.τ.map_ofs hxX hxwX (fun i => hs _) (fun i => hs' _), hxb, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
      exact (ofs_neg_vma _ y').symm
    rw [hL0]
    by_cases hy' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
    · obtain ⟨z, ⟨hzX, -⟩, rfl⟩ := hy'
      rw [G.τ.transportL_map_mem _ hzX hzX, Qsd_apply]
      by_contra hne
      have hgb : g (bc G.T.toDomSeq z) ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
      have hb1 := hg _ hgb
      obtain ⟨-, hbz⟩ := G.bc_ofs z
      have hscz : G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
        rw [← sc_bc G.T.toDomSeq z]
        exact G.sc_near_le hq fun i => (hb1 i).trans (by omega)
      have hw : ∀ i, |(-(bc G.T.toDomSeq z i - z i).valMinAbs)| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
        fun i => by rw [abs_neg]; exact (hbz i).trans (hhalf _ hscz)
      have h2 := G.near_ofs q hb1 hw (by omega)
      rw [← ofs_neg_vma] at h2
      exact hy ⟨z, fun i => (h2 i).trans (by omega), rfl⟩
    · rw [G.τ.transportL_nmem _ hy']

end WGrid

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- **`eq:walk-locality` for `D_𝐔h²_□`** (`lem:local-units`(ii)). -/
theorem famTransport_luD [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportF1 G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceOperators.D0L (PairConcrete.aC G.T) Φ.U ∘ₗ hmulL (fun x => hWDir _ G.hM G.hR G.hD q.1 x ^ 2)))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceOperators.D0L (PairConcrete.aC G.T') Φ.U ∘ₗ hmulL (fun x => hWDir _ G.hM' G.hR' G.hD' q.1 x ^ 2))) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [G.h2_transport hok f]
    funext μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [GridMap.transportF1_apply]
    show Dfw (PairConcrete.aC G.T') Φ'.U (G.τ.σ μ) _ = G.τ.transportL G.X (Dfw (PairConcrete.aC G.T) Φ.U μ _)
    rw [Dfw_eq, Dfw_eq, ← permSel_some, G.diffSel_transport hok _ (G.h2_supp q.1 f) _, map_smul]
    show ((SequenceAverages.a0 G.T' : ℝ) : ℂ)⁻¹ • _ = ((SequenceAverages.a0 G.T : ℝ) : ℂ)⁻¹ • _
    rw [G.a0_eq]

/-- A difference operator of the transport of any function, at the image of a site of `□̃⁰`. -/
lemma diffSel_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    {z : Site (SequenceAverages.N0 G.T)} (hzX : z ∈ G.X) (hz : z ∈ enl q 0) (𝒟 : Option (Bool × Fin 4)) :
    diffSel U' (permSel G.τ.σ 𝒟) (G.τ.transportL G.X g) (G.τ.map z) = diffSel U 𝒟 g z := by
  have hP : 1 ≤ G.S.L ^ (G.mw + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  have hR1 : (1 : ℤ) ≤ (G.R q.1 : ℤ) := by
    have := G.hRR _ hq.2.2.1 0 (Nat.zero_le _)
    omega
  have hN : (2 : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have h : 8 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T := G.hsm
    omega
  have hN' : (2 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have h : 8 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := G.hsm'
    omega
  have hb := G.box_near hq hz
  have hNw : (2 : ℤ) < (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := hN
  have hNw' : (2 : ℤ) < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := hN'
  have hm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) →
      G.τ.map (LatticePaths.ofs z v) = LatticePaths.ofs (G.τ.map z) (v ∘ G.τ.σ.symm) := fun v hv =>
    G.τ.map_ofs hzX (hb v fun i => (hv i).trans hR1).1 (fun i => by have := hv i; omega)
      fun i => by have := hv i; omega
  refine diffSel_agreeP (fun v hv μ => ?_) (fun v hv => ?_) 𝒟
  · have hv1 : ∀ i, |v i| ≤ 1 := fun i => by simpa using hv i
    rw [← hm v hv1]
    exact (hb v fun i => (hv1 i).trans hR1).2.1 μ
  · rw [← hm v hv]
    exact G.τ.transportL_map_mem g (hb v fun i => (hv i).trans hR1).1 (hb v fun i => (hv i).trans hR1).1

/-- **`1_{Ω_D}h²_□`** at the sites of `X`. -/
lemma h2c_map {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X)
    (h1 : h2c G.hD q z ≠ 0 ∨ h2c G.hD' (G.cm q) (G.τ.map z) ≠ 0) :
    h2c G.hD' (G.cm q) (G.τ.map z) = h2c G.hD q z := by
  have hc : (G.T').ef (G.τ.map z) ∈ G.ΩD' ↔ (G.T).ef z ∈ G.ΩD := G.hDcorr z hz
  have h := G.hmapH hq z hz (h1.imp (fun h h0 => h (h2c_zero G.hD h0)) fun h h0 => h (h2c_zero G.hD' h0))
  unfold h2c h2D
  rw [h]
  by_cases hx : (G.T).ef z ∈ G.ΩD
  · rw [ite_eq_left hx, ite_eq_left (hc.2 hx)]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx (hc.1 h)]

/-- **`eq:walk-locality` for `1_{Ω_D}h²_□D^*_𝐔`** (`lem:local-units`(ii)). -/
theorem famTransport_cutDs [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (hmulL (h2c G.hD q.1) ∘ₗ SequenceOperators.Ds1L (PairConcrete.aC G.T) Φ.U))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (hmulL (h2c G.hD' q.1) ∘ₗ SequenceOperators.Ds1L (PairConcrete.aC G.T') Φ.U)) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok A => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    obtain ⟨hs, hs'⟩ := G.hsuppX hok
    refine mul_transport' G.τ (h2c G.hD q.1) (h2c G.hD' (G.cm q.1))
      (fun z hz => ⟨hs z fun h0 => hz (h2c_zero G.hD h0), hs z fun h0 => hz (h2c_zero G.hD h0)⟩)
      (fun y hy => hs' y fun h0 => hy (h2c_zero G.hD' h0)) (fun z hz h1 => G.h2c_map hok hz h1)
      (SequenceOperators.Ds1L (PairConcrete.aC G.T) Φ.U A) _ fun z hzX hz => ?_
    have hze : z ∈ enl q.1 0 := hWDir_ne_enl G.hD q.1 fun h0 => hz (h2c_zero G.hD h0)
    show Ds1 (PairConcrete.aC G.T') Φ'.U _ (G.τ.map z) = Ds1 (PairConcrete.aC G.T) Φ.U A z
    rw [Ds1_eq, Ds1_eq, Finset.sum_apply, Finset.sum_apply]
    refine (Equiv.sum_comp G.τ.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
    rw [GridMap.transportF1_apply]
    show ((SequenceAverages.a0 G.T' : ℝ) : ℂ)⁻¹ • diffSel Φ'.U (permSel G.τ.σ (some (true, μ)))
        (G.τ.transportL G.X (A μ)) (G.τ.map z) =
      ((SequenceAverages.a0 G.T : ℝ) : ℂ)⁻¹ • diffSel Φ.U (some (true, μ)) (A μ) z
    rw [G.diffSel_near hok (A μ) hzX hze, G.a0_eq]

/-- **`eq:walk-locality` for `Q'h²_□`** (`lem:local-units`(ii)). -/
theorem famTransport_luQd [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (Qd G.T Φ.U * hmulL (fun x => hWDir _ G.hM G.hR G.hD q.1 x ^ 2)))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (Qd G.T' Φ.U * hmulL (fun x => hWDir _ G.hM' G.hR' G.hD' q.1 x ^ 2))) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp]
    have hL1 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by positivity
    rw [G.h2_transport hok f, G.Qd_transport hok _ fun x hx i =>
      (G.enl0_near hok (G.h2_supp q.1 f x hx) i).trans (by omega)]

/-- **`eq:walk-locality` for `Q'^*h²_□`** (`lem:local-units`(ii)). -/
theorem famTransport_luQsd [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (Qsd G.T Φ.U * hmulL (fun x => hWDir _ G.hM G.hR G.hD q.1 x ^ 2)))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (Qsd G.T' Φ.U * hmulL (fun x => hWDir _ G.hM' G.hR' G.hD' q.1 x ^ 2))) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp]
    rw [G.h2_transport hok f, G.Qsd_transport hok _ fun x hx => G.enl0_near hok (G.h2_supp q.1 f x hx)]

end WGrid

end GridMaps
end CoreLean
