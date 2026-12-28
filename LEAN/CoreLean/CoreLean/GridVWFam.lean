module

public import CoreLean.GridRC
public import CoreLean.GridTW
public import CoreLean.GridVW
public import CoreLean.GridVWTerms

@[expose] public section

/-! # The transposed walks of `lem:vertex-walks`(ii) under grid maps

The second and third groups of `lem:vertex-walks`(ii) compose the transposed walks `G'^T_ω` with the operators
`a₀²·`, `a₀D^*_{𝐔,μ}` and `Δ_𝐔ψ'`. The transposed walk reads its argument through `h_□` of its first cube
(`walkTLinear_congr`), so it commutes with the transports on arguments which agree on `□̃⁰` with the transport of the
argument (`W_loc_transport`); the differences and the Laplacian at the sites of `□̃⁰` read the unit boxes, on which the
configurations agree at a cube with `CubeOK` (`W_Dbw_transport`, `W_Lap_transport`). The family of the transposed walks
with any terms built from the walk is transported with the bijection `eIx` of the reversed walks
(`famTransport_supGen`).
* `WGrid.enl0_X`, `WGrid.W_loc_transport`, `WGrid.W_transport`, `WGrid.W_Dbw_transport`, `WGrid.W_Lap_transport`,
  `WGrid.famTransport_supGen`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths Complex PartitionUnity RetainedUnit SmallFieldDecay
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- The cube `□̃⁰` of a cube with `CubeOK` lies in `X`. -/
lemma enl0_X {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) : enl q 0 ⊆ G.X := fun z hz => by
  have := (G.near_box hq hz 0 (fun i => by simp)).1
  rwa [ofs_zero] at this

/-- **The transposed walk reads its argument on `□̃⁰` of its first cube**: arguments which agree there with the
transport of an argument are carried to the transport of the walk of the argument. -/
theorem W_loc_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (g : Site (SequenceAverages.N0 G.T) → Mat)
    (g' : Site (SequenceAverages.N0 G.T') → Mat) (hg : ∀ z ∈ enl q 0, g' (G.τ.map z) = g z) :
    scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) g' =
      G.τ.transportL G.X (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l g) := by
  have hq := hc q List.mem_cons_self
  have hd : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) g' =
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X g) := by
    funext y
    change ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • g' y =
      ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • G.τ.transportL G.X g y
    by_cases h0 : hWDir _ G.hM' G.hR' G.hD' (G.cm q) y = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · congr 1
      have hqn := hq.2.2.1
      have hsub := G.enl0_X hq
      have hy : y ∈ enl (G.cm q) 0 := hWDir_ne_enl G.hD' (G.cm q) h0
      have hsm4 : 4 * (0 + 1) * G.T.L ^ (G.T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
        have := G.hsm
        have hT : SequenceAverages.N0 G.T = SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) := rfl
        have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
        show 4 * (0 + 1) * G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ _
        omega
      obtain ⟨z, hz, rfl⟩ := G.τ.enl_image G.hk G.hL rfl q (by omega) 0 hsub hsm4 hy
      rw [G.τ.transportL_map_mem _ (hsub hz) (hsub hz)]
      exact hg z hz
  rw [walkTLinear_congr G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) hd]
  exact walkTLinear_transport G.hme G.heM G.heM' G.hD G.hD' (G.τ.transportL G.X) U U' G.cm q l
    (G.F hq) (fun c hc' w => G.E (hc c (List.mem_cons_of_mem q hc')) w) g

/-- **`G'^T_ω` under the transports.** -/
theorem W_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (f : Site (SequenceAverages.N0 G.T) → Mat) :
    scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l f) :=
  G.W_loc_transport q l hc f _ fun z hz =>
    G.τ.transportL_map_mem _ (G.enl0_X (hc q List.mem_cons_self) hz) (G.enl0_X (hc q List.mem_cons_self) hz)

/-- The configurations and a function and its transport agree on the unit boxes around the sites of `□̃⁰`. -/
lemma unit_agree [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0)
    (f : Site (SequenceAverages.N0 G.T) → Mat) :
    AgreeP G.τ.σ U U' z (G.τ.map z) 1 ∧ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) →
      G.τ.transportL G.X f (ofs (G.τ.map z) (w ∘ G.τ.σ.symm)) = f (ofs z w) := by
  have hzX := G.enl0_X hq hz
  have hb := G.near_box hq hz
  have hN := G.hNB _ hq.2.2.1
  have hN' := G.hNB' _ hq.2.2.1
  have hρ3 := G.hρB3 _ hq.2.2.1
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  refine ⟨G.τ.agreeP_of_box hzX hb (by push_cast; omega) (by push_cast; omega), fun w hw => ?_⟩
  have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
  have hs' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hw i; omega
  rw [← G.τ.map_ofs hzX (hb w hw).1 hs hs']
  exact G.τ.transportL_map_mem f (hb w hw).1 (hb w hw).1

/-- **`G'^T_ωD^*_{𝐔,μ}` under the transports.** -/
theorem W_Dbw_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (μ : Fin 4) (f : Site (SequenceAverages.N0 G.T) → Mat) :
    scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm)
        (DbwL G.T' U' (G.τ.σ μ) (G.τ.transportL G.X f)) =
      G.τ.transportL G.X (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l (DbwL G.T U μ f)) := by
  refine G.W_loc_transport q l hc _ _ fun z hz => ?_
  obtain ⟨hU, hf⟩ := G.unit_agree (hc q List.mem_cons_self) hz f
  rw [DbwL_apply, DbwL_apply]
  exact diffSel_agreeP hU hf (some (true, μ))

/-- **`G'^T_ωΔ_𝐔` under the transports.** -/
theorem W_Lap_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (f : Site (SequenceAverages.N0 G.T) → Mat) :
    scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm)
        (LapM U' (G.τ.transportL G.X f)) =
      G.τ.transportL G.X (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l (LapM U f)) := by
  refine G.W_loc_transport q l hc _ _ fun z hz => ?_
  obtain ⟨hU, hf⟩ := G.unit_agree (hc q List.mem_cons_self) hz f
  exact lap_agreeP 1 hU hf

/-- **`eq:walk-locality` for families on the reversed walks** whose terms correspond at the quadruples for which the
cubes of the walk have `CubeOK`; the index bijection is `eIx`. -/
theorem famTransport_supGen [NeZero N] {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (K : G.Ix → Quad G.T N → E₁ →L[ℂ] E₂) (K' : G.Ix' → Quad G.T' N → E₁' →L[ℂ] E₂')
    (hK : ∀ (ι : {ι : G.Ix // (G.ω RW ι).X ⊆ G.X}) (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      (∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.CubeOK Φ.U Φ'.U c) → ∀ f, K' (G.eIx RW ι).1 Φ' (T₁ f) = T₂ (K ι.1 Φ f)) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω RW) K (G.ω' RW) K' := by
  refine ⟨G.eIx RW, fun ι => ⟨?_, fun Φ Φ' _ hEq f => ?_⟩⟩
  · show ((G.cm ι.1.1.1 :: ι.1.1.2.map G.cm).map fun c => (c, 0)).reverse =
      (((ι.1.1.1 :: ι.1.1.2).map fun c => (c, 0)).reverse).map fun c => (G.cm c.1, c.2)
    simp only [List.map_reverse, List.map_map, List.map_cons, Function.comp_def]
  · have hgood := G.goods ι
    have hωX : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, enl c 9 ⊆ (G.ω RW ι.1).X :=
      (walkX_sub_iff Fact.out _ _ ι.1.2.1 ι.1.2.2 _).1 subset_rfl
    have hU : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 →
        Φ'.U (G.τ.σ μ) (G.τ.map z) = Φ.U μ z := fun c hc z hz μ hzμ => by
      have hz1 := hωX c hc hz
      have hz2 := hωX c hc hzμ
      have hzX := ι.2 hz1
      have hzX' := ι.2 hz2
      have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    exact hK ι Φ Φ' (fun c hc => G.cubeOK_of_region Φ.U Φ'.U c (hgood c hc).1 (hgood c hc).2 (hU c hc)
        (hEq.2.imp id fun hg z hz => hg z (hωX c hc hz))) f

/-- The transport of the sources is additive. -/
lemma transportSrc_add (s t : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
    Form1 N (SequenceAverages.N0 G.T)) :
    G.τ.transportSrc G.X (s + t) = G.τ.transportSrc G.X s + G.τ.transportSrc G.X t :=
  Prod.ext (funext fun μ => funext fun ν => map_add _ _ _) (Prod.ext (map_add _ _ _) (funext fun μ => map_add _ _ _))

/-- **The row of the transposed terms**: `(g, A, s) ↦ W₂g + Σ_μ W_{3,μ}A_μ + W₄s`. -/
def rowOp {S : SeqDom}
    (A2 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (A3 : Fin 4 → (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (A4 : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ]
      Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    ((Site (SequenceAverages.N0 S) → Mat) × Form1 N (SequenceAverages.N0 S) × (Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) →L[ℂ]
      Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
  A2.comp (ContinuousLinearMap.fst ℂ _ _) +
    ((A3 0).comp ((ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))) +
    ((A3 1).comp ((ContinuousLinearMap.proj 1).comp ((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))) +
    ((A3 2).comp ((ContinuousLinearMap.proj 2).comp ((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))) +
    (A3 3).comp ((ContinuousLinearMap.proj 3).comp ((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _)))))) +
    A4.comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))

/-- The row, written with the sum over the directions. -/
lemma rowOp_apply {S : SeqDom}
    (A2 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (A3 : Fin 4 → (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (A4 : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ]
      Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (v) :
    rowOp A2 A3 A4 v = A2 v.1 + ∑ μ, A3 μ (v.2.1 μ) + A4 v.2.2 := by
  rw [Fin.sum_univ_four, add_assoc (A3 0 _ + A3 1 _), add_assoc (A3 0 _)]
  rfl

/-- **The column of the one-cube terms**: `u ↦ (X₀u, (X_μu)_μ, 𝒩u)`. -/
def colOp {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X0 : E →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)) (Xm : Fin 4 → E →L[ℂ] (Site (SequenceAverages.N0 S) → Mat))
    (Nn : E →L[ℂ] Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    E →L[ℂ] ((Site (SequenceAverages.N0 S) → Mat) × Form1 N (SequenceAverages.N0 S) × (Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :=
  X0.prod ((ContinuousLinearMap.pi Xm).prod Nn)

/-- The transport of the triples `(g, A, s)`. -/
def transportV (v : (Site (SequenceAverages.N0 G.T) → Mat) × Form1 N (SequenceAverages.N0 G.T) ×
    (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T))) :
    (Site (SequenceAverages.N0 G.T') → Mat) × Form1 N (SequenceAverages.N0 G.T') ×
      (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T')) :=
  (G.τ.transportL G.X v.1, G.τ.transportF1 G.X v.2.1, G.τ.transportSrc G.X v.2.2)

/-- **The row under the transports**, from the identities of its entries. -/
lemma rowOp_transport {A2 : (Site (SequenceAverages.N0 G.T) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 G.T) ×
      Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)}
    {A3 : Fin 4 → (Site (SequenceAverages.N0 G.T) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 G.T) ×
      Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)}
    {A4 : (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T))
      →L[ℂ] Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)}
    {A2' : (Site (SequenceAverages.N0 G.T') → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T')}
    {A3' : Fin 4 → (Site (SequenceAverages.N0 G.T') → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T')}
    {A4' : (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form2 N (SequenceAverages.N0 G.T') ×
        Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T')}
    (h2 : ∀ g, A2' (G.τ.transportL G.X g) = G.τ.transportSrc G.X (A2 g))
    (h3 : ∀ μ g, A3' (G.τ.σ μ) (G.τ.transportL G.X g) = G.τ.transportSrc G.X (A3 μ g))
    (h4 : ∀ s, A4' (G.τ.transportSrc G.X s) = G.τ.transportSrc G.X (A4 s)) (v) :
    rowOp A2' A3' A4' (G.transportV v) = G.τ.transportSrc G.X (rowOp A2 A3 A4 v) := by
  rw [rowOp_apply, rowOp_apply]
  have hs : ∀ F : Fin 4 → Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
      Form1 N (SequenceAverages.N0 G.T), G.τ.transportSrc G.X (∑ μ, F μ) = ∑ μ, G.τ.transportSrc G.X (F μ) := fun F => by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, G.transportSrc_add, G.transportSrc_add, G.transportSrc_add]
  rw [G.transportSrc_add, G.transportSrc_add, hs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (h2 _) ?_) (h4 _)
  refine (Equiv.sum_comp G.τ.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  exact (congrArg (A3' (G.τ.σ μ)) (GridMap.transportF1_apply G.τ G.X v.2.1 μ)).trans (h3 μ _)

/-- **The column under the transports**, from the identities of its entries. -/
lemma colOp_transport {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (T₁ : E → E') {X0 : E →L[ℂ] (Site (SequenceAverages.N0 G.T) → Mat)}
    {Xm : Fin 4 → E →L[ℂ] (Site (SequenceAverages.N0 G.T) → Mat)}
    {Nn : E →L[ℂ] Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)}
    {X0' : E' →L[ℂ] (Site (SequenceAverages.N0 G.T') → Mat)}
    {Xm' : Fin 4 → E' →L[ℂ] (Site (SequenceAverages.N0 G.T') → Mat)}
    {Nn' : E' →L[ℂ] Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')}
    (h0 : ∀ u, X0' (T₁ u) = G.τ.transportL G.X (X0 u)) (hm : ∀ μ u, Xm' (G.τ.σ μ) (T₁ u) = G.τ.transportL G.X (Xm μ u))
    (hn : ∀ u, Nn' (T₁ u) = G.τ.transportSrc G.X (Nn u)) (u : E) :
    colOp X0' Xm' Nn' (T₁ u) = G.transportV (colOp X0 Xm Nn u) :=
  Prod.ext (h0 u) (Prod.ext (funext (G.τ.σ.forall_congr_right.1 fun μ =>
    (hm μ u).trans (GridMap.transportF1_apply G.τ G.X (fun μ => Xm μ u) μ).symm)) (hn u))

/-- The transport of the zero source is zero. -/
lemma transportSrc_zero :
    G.τ.transportSrc G.X (0 : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
      Form1 N (SequenceAverages.N0 G.T)) = 0 :=
  Prod.ext (funext fun μ => funext fun ν => map_zero _) (Prod.ext (map_zero _) (funext fun μ => map_zero _))

/-- The transposed terms of the second group: `a₀²G'^T_ω`, `a₀G'^T_ωD^*_{𝐔,μ}`, `G'^T_ωΔ_𝐔ψ'`, embedded in the
sources (`vwiiK`). -/
abbrev vwRowK (S : SeqDom) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (j : SupIdx hD)
    (Φ : Quad S N) :=
  rowOp (embC (S := S) (N := N) (LinearMap.toContinuousLinearMap (PairConcrete.aC S ^ 2 •
      scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)))
    (fun μ => embC (S := S) (N := N) (LinearMap.toContinuousLinearMap (PairConcrete.aC S •
      scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * DbwL S Φ.U μ)))
    ((embC (S := S) (N := N) ((LinearMap.toContinuousLinearMap
      (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC)

/-- **`eq:walk-locality` for the row of the transposed terms** on the reversed walks. -/
theorem famTransport_vwRow [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportV (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω RW)
      (vwRowK G.T G.hme G.heM G.hD) (G.ω' RW) (vwRowK G.T' G.hme G.heM' G.hD') := by
  refine G.famTransport_supGen _ _ 𝔔 RW _ _ fun ι Φ Φ' hok v => G.rowOp_transport (fun g => ?_) (fun μ g => ?_)
    (fun s => ?_) v
  · show embS G.T' N ((PairConcrete.aC G.T' ^ 2 • scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U
        (G.cm ι.1.1.1) (ι.1.1.2.map G.cm)) (G.τ.transportL G.X g)) =
      G.τ.transportSrc G.X (embS G.T N ((PairConcrete.aC G.T ^ 2 •
        scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U ι.1.1.1 ι.1.1.2) g))
    rw [LinearMap.smul_apply, LinearMap.smul_apply, G.aC_eq, G.W_transport ι.1.1.1 ι.1.1.2 hok g, ← map_smul,
      G.embS_transport]
  · show embS G.T' N ((PairConcrete.aC G.T' • scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U
        (G.cm ι.1.1.1) (ι.1.1.2.map G.cm) * DbwL G.T' Φ'.U (G.τ.σ μ)) (G.τ.transportL G.X g)) =
      G.τ.transportSrc G.X (embS G.T N ((PairConcrete.aC G.T •
        scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U ι.1.1.1 ι.1.1.2 * DbwL G.T Φ.U μ) g))
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply, G.aC_eq,
      G.W_Dbw_transport ι.1.1.1 ι.1.1.2 hok μ g, ← map_smul, G.embS_transport]
  · show embS G.T' N (scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U
        (G.cm ι.1.1.1) (ι.1.1.2.map G.cm) (LapM Φ'.U (G.τ.transportL G.X s.2.1))) =
      G.τ.transportSrc G.X (embS G.T N (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U ι.1.1.1 ι.1.1.2
        (LapM Φ.U s.2.1)))
    rw [G.W_Lap_transport ι.1.1.1 ι.1.1.2 hok s.2.1, G.embS_transport]

variable [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)

/-- **`eq:walk-locality` for the column `(ℒ^{0,λ}_□, ℒ^{μ,λ}_□, 𝒩'_□)` of one cube.** -/
theorem famTransport_vwCol {GG : GaugeGroup N} (hG : GG.LieInput) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) G.transportV 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (G.ω1r RW 0 (Nat.zero_le _))
      (fun q Φ => colOp ((piL hG G.T).comp (LinearMap.toContinuousLinearMap (L0LL G.hD q.1 Φ)))
        (fun μ => (piL hG G.T).comp (LinearMap.toContinuousLinearMap (LmuLL G.hD q.1 Φ μ)))
        (LinearMap.toContinuousLinearMap (NpL hG G.hD q.1 Φ (-(I / 2)))))
      (G.ω1r' RW 0 (Nat.zero_le _))
      (fun q Φ => colOp ((piL hG G.T').comp (LinearMap.toContinuousLinearMap (L0LL G.hD' q.1 Φ)))
        (fun μ => (piL hG G.T').comp (LinearMap.toContinuousLinearMap (LmuLL G.hD' q.1 Φ μ)))
        (LinearMap.toContinuousLinearMap (NpL hG G.hD' q.1 Φ (-(I / 2))))) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    refine G.colOp_transport _ (fun u => ?_) (fun μ u => ?_) (fun u => ?_) f
    · show piL hG G.T' (L0LL G.hD' (G.cm q.1) Φ' (G.τ.transportL G.X u)) =
        G.τ.transportL G.X (piL hG G.T (L0LL G.hD q.1 Φ u))
      rw [G.L0LL_transport hok hg hE u, G.piL_transport hG]
    · show piL hG G.T' (LmuLL G.hD' (G.cm q.1) Φ' (G.τ.σ μ) (G.τ.transportL G.X u)) =
        G.τ.transportL G.X (piL hG G.T (LmuLL G.hD q.1 Φ μ u))
      rw [G.LmuLL_transport hok hg hE μ u, G.piL_transport hG]
    · exact G.NpL_transport hG hok hg hE _ u

/-- **`eq:walk-locality` for the column `(ℒ^{0,A}_□, ℒ^{μ,A}_□, 0)` of one cube.** -/
theorem famTransport_vwCol3 {GG : GaugeGroup N} (hG : GG.LieInput) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) G.transportV 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (G.ω1r RW 0 (Nat.zero_le _))
      (fun q Φ => colOp ((piL hG G.T).comp (LinearMap.toContinuousLinearMap (L0AL G.hD q.1 Φ)))
        (fun μ => (piL hG G.T).comp (LinearMap.toContinuousLinearMap (LmuAL G.hD q.1 Φ μ))) 0)
      (G.ω1r' RW 0 (Nat.zero_le _))
      (fun q Φ => colOp ((piL hG G.T').comp (LinearMap.toContinuousLinearMap (L0AL G.hD' q.1 Φ)))
        (fun μ => (piL hG G.T').comp (LinearMap.toContinuousLinearMap (LmuAL G.hD' q.1 Φ μ))) 0) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    refine G.colOp_transport _ (fun u => ?_) (fun μ u => ?_) (fun u => ?_) f
    · show piL hG G.T' (L0AL G.hD' (G.cm q.1) Φ' (G.τ.transportF1 G.X u)) =
        G.τ.transportL G.X (piL hG G.T (L0AL G.hD q.1 Φ u))
      rw [G.L0AL_transport hok hg hE u, G.piL_transport hG]
    · show piL hG G.T' (LmuAL G.hD' (G.cm q.1) Φ' (G.τ.σ μ) (G.τ.transportF1 G.X u)) =
        G.τ.transportL G.X (piL hG G.T (LmuAL G.hD q.1 Φ μ u))
      rw [G.LmuAL_transport hok hg hE μ u, G.piL_transport hG]
    · show (0 : Form2 N (SequenceAverages.N0 G.T') × (Site (SequenceAverages.N0 G.T') → Mat) ×
        Form1 N (SequenceAverages.N0 G.T')) = G.τ.transportSrc G.X 0
      rw [G.transportSrc_zero]

/-- **`eq:walk-locality` for `𝓜_□` of one cube.** -/
theorem famTransport_vwM :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (G.ω1r RW 0 (Nat.zero_le _)) (fun q Φ => LinearMap.toContinuousLinearMap (MopL G.hD q.1 Φ))
      (G.ω1r' RW 0 (Nat.zero_le _)) (fun q Φ => LinearMap.toContinuousLinearMap (MopL G.hD' q.1 Φ)) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.MopL_transport hok hg hE f

/-- **`eq:walk-locality` for `𝒞_□` of one cube.** -/
theorem famTransport_vwC :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (G.ω1r RW 0 (Nat.zero_le _)) (fun q _ => LinearMap.toContinuousLinearMap (CopL (N := N) G.hD q.1))
      (G.ω1r' RW 0 (Nat.zero_le _)) (fun q _ => LinearMap.toContinuousLinearMap (CopL (N := N) G.hD' q.1)) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.CopL_transport hok f

/-- **`eq:walk-locality` for `𝒮_□` of one cube.** -/
theorem famTransport_vwS :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (G.ω1r RW 0 (Nat.zero_le _)) (fun q _ => LinearMap.toContinuousLinearMap (SdivL (N := N) G.hD q.1))
      (G.ω1r' RW 0 (Nat.zero_le _)) (fun q _ => LinearMap.toContinuousLinearMap (SdivL (N := N) G.hD' q.1)) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.SdivL_transport hok f

/-- **`eq:walk-locality` for `𝒮_□ = h_□²` of one cube** on the `0`-forms (`vwSq`). -/
theorem famTransport_vwSq :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW 0 (Nat.zero_le _)) (vwSq (N := N) G.hD) (G.ω1r' RW 0 (Nat.zero_le _))
      (vwSq (N := N) G.hD') :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok hg hE f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.h2_transport hok f

end WGrid

end GridMaps
end CoreLean
