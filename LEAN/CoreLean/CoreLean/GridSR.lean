module

public import CoreLean.SRStmt
public import CoreLean.GridUI1
public import CoreLean.GridParamW
public import CoreLean.GridUE3

@[expose] public section

/-! # The families of `lem:square-root-walks` under grid maps

The family of `Γ_S^{-1/2}` is `1_S(∫_0^{γ_r}w(x)K₁(x) dx ∪ ∫_0^{1/γ_r}w(s)𝒦(s) ds)1_S`, `w(x) = π^{-1}x^{-1/2}`
(`square_root_walks_perS`), with the family `K₁(x)` of `lem:unit-second-entry`(iii) and the family `𝒦(s)` of
`(1_S + s(Γ⁰ + Γ^J))^{-1}` (`lfK`), built from `1_Sh̄²_□` (`idTerm`), the family of `lem:unit-form-walks`(i), and that
of `lem:unit-second-entry`(ii). With one bijection for all values of the parameter (`FamTransportP`), the integrals over
the parameter are carried, the transport of the data being continuous and linear (`famTransport_integral`), for
families which are integrable in the parameter in both settings. So the family is carried (`famTransport_sqrt`).
* `WGrid.idTerm_transport`, `WGrid.famTransport_idTerm`, `WGrid.famTransportP_lfFN`, `WGrid.famTransportP_lfK`,
  `WGrid.famTransportP_Kx`, `WGrid.famTransport_integral`, `WGrid.famTransport_sqrt`. -/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid)

/-- **`1_Sh̄²_□` under the transport of the data**, at a cube with `CubeOK`, for sets of bonds which correspond at the
bonds with their first end in `X`. -/
lemma idTerm_transport {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q})
    (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) (hq' : q'.1 = G.cm q.1)
    (hq : G.CubeOK U U' q.1) (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    idTerm G.hD' Sset' q' (G.transportD f) = G.transportD (idTerm G.hD Sset q f) := by
  classical
  obtain ⟨c₀, hc₀⟩ := q'
  simp only at hq'
  subst hq'
  funext c'
  show (if c' ∈ Sset' then ((hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) (initialFine G.T' c') ^ 2 : ℝ) : ℂ) else 0) •
    G.transportD f c' = G.transportD (idTerm G.hD Sset q f) c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map]
    show _ = (if c ∈ Sset then ((hWDir _ G.hM G.hR G.hD q.1 (initialFine G.T c) ^ 2 : ℝ) : ℂ) else 0) • f c
    have hh : hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) (initialFine G.T' (G.lbMap c hc)) =
        hWDir _ G.hM G.hR G.hD q.1 (initialFine G.T c) := by
      rw [G.initialFine_lbMap]
      by_cases h0 : hWDir _ G.hM G.hR G.hD q.1 (initialFine G.T c) ≠ 0 ∨
          hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) (G.τ.map (initialFine G.T c)) ≠ 0
      · rw [G.hmapH hq _ hc h0]
      · push Not at h0
        rw [h0.1, h0.2]
    by_cases hm : c ∈ Sset
    · rw [if_pos ((hSs c hc).2 hm), if_pos hm, hh]
    · rw [if_neg (fun h' => hm ((hSs c hc).1 h')), if_neg hm]
  · rw [G.transportD_nmem _ h, G.transportD_nmem _ h, smul_zero]

/-- **`eq:walk-locality` for the family `1_Sh̄²_□`** on the walks `((□, 0))`. -/
theorem famTransport_idTerm {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (idWalk G.hD (RW := RW))
      (fun q (_ : Quad G.T N) => idTerm (N := N) G.hD Sset q) (idWalk G.hD' (RW := RW))
      (fun q (_ : Quad G.T' N) => idTerm (N := N) G.hD' Sset' q) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok _ _ f =>
    G.idTerm_transport hSs q q' hq' hok f

variable {RW : ℕ} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- The scalar multiples of the data commute with the transport. -/
lemma transportD_smul (a : ℂ) (g : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    G.transportD (a • g) = a • G.transportD g :=
  map_smul G.transportDl a g

/-- **`eq:walk-locality` for the family of `(1_S + sΓ⁰)^{-1}`** (`lfFN`), with the parameter `s`. -/
theorem famTransportP_lfFN {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset)
    {I I' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω' Γf') :
    FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (lfN G.hD ω)
      (lfFN G.hD Sset ω Γf) (lfN G.hD' ω') (lfFN G.hD' Sset' ω' Γf') := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hs : FamTransportP (P := ℝ) G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω
      (fun s ι Φ => (-(s : ℂ)) • Γf ι Φ) ω' (fun s ι Φ => (-(s : ℂ)) • Γf' ι Φ) :=
    (hΓ.toP.comp_left (T₃ := G.transportD)
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ))
      fun (s : ℝ) g => (G.transportD_smul _ g).symm).congr
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
  have hc := FamTransportP.chains hs (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact (G.famTransport_idTerm hSs 𝔔 RW).toP.sumElim hc

/-- **`eq:walk-locality` for the family of `(1_S + s(Γ⁰ + Γ^J))^{-1}`** (`lfK`), with the parameter `s`. -/
theorem famTransportP_lfK {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset)
    {I I' J J' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂) :
    FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (lfW G.hD ω ν)
      (lfK G.hD Sset ω Γf ν Γ'f) (lfW G.hD' ω₂ ν₂) (lfK G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hN := G.famTransportP_lfFN hSs hΓ
  have hs : FamTransportP (P := ℝ) G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν
      (fun s κ Φ => -((s : ℂ) • Γ'f κ Φ)) ν₂ (fun s κ Φ => -((s : ℂ) • Γ'f₂ κ Φ)) :=
    (hΓ'.toP.comp_left (T₃ := G.transportD)
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ))
      fun (s : ℝ) g => (G.transportD_smul _ g).symm).congr
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, neg_smul])
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, neg_smul])
  have hc := FamTransportP.chains (G.famTransportP_prodW hs hN) (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact hN.sumElim (G.famTransportP_prodW hN hc)

/-- **`eq:walk-locality` for the family `K₀ ∪ K₀·chains(−K_f·K₀)`** of `lem:unit-second-entry`(iii), with the
parameter of `K₀`. -/
theorem famTransportP_Kx {P : Type*} {I I' J₀ J₀' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {Kf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Kf' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {ω₀ : J₀ → RWalk G.hD RW} {ω₀' : J₀' → RWalk G.hD' RW}
    {K₀ : P → J₀ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₀' : P → J₀' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hf : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Kf ω' Kf')
    (h₀ : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₀ K₀ ω₀' K₀') :
    FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₀ (prodW ω₀ (serW (prodW ω ω₀))))
      (fun p => Sum.elim (K₀ p) (prodK (ω := ω₀) (ω' := serW (prodW ω ω₀)) (K₀ p)
        (serK (ω := prodW ω ω₀) (prodK (ω := ω) (ω' := ω₀) (fun ι Φ => -Kf ι Φ) (K₀ p)))))
      (Sum.elim ω₀' (prodW ω₀' (serW (prodW ω' ω₀'))))
      (fun p => Sum.elim (K₀' p) (prodK (ω := ω₀') (ω' := serW (prodW ω' ω₀')) (K₀' p)
        (serK (ω := prodW ω' ω₀') (prodK (ω := ω') (ω' := ω₀') (fun ι Φ => -Kf' ι Φ) (K₀' p))))) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hn : FamTransportP (P := P) G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω
      (fun _ ι Φ => -Kf ι Φ) ω' (fun _ ι Φ => -Kf' ι Φ) := (hf.neg G.transportD_neg).toP
  have hc := FamTransportP.chains (G.famTransportP_prodW hn h₀) (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact h₀.sumElim (G.famTransportP_prodW h₀ hc)

/-- **`eq:walk-locality` for the integral of a family over its parameter**, for families integrable in the parameter
in both settings: the transport of the data is continuous and linear. -/
theorem famTransport_integral {μ : Measure ℝ} {I I' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {K : ℝ → I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : ℝ → I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (h : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    (hI : ∀ ι Φ, Integrable (fun x => K x ι Φ) μ) (hI' : ∀ ι Φ, Integrable (fun x => K' x ι Φ) μ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω
      (fun ι Φ => ∫ x, K x ι Φ ∂μ) ω' (fun ι Φ => ∫ x, K' x ι Φ ∂μ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  rw [ContinuousLinearMap.integral_apply (hI' _ _), ContinuousLinearMap.integral_apply (hI _ _)]
  have h1 : ∀ x, K' x (e ι).1 Φ' (G.transportD f) = G.transportDc (K x ι.1 Φ f) := fun x =>
    (he ι).2 x Φ Φ' hΦ hE f
  simp_rw [h1]
  exact ContinuousLinearMap.integral_comp_comm G.transportDc ((hI _ _).apply_continuousLinearMap f)

/-- **`eq:walk-locality` for the family of `lem:square-root-walks`**
(`1_S(∫_0^{γ_r}w K₁ ∪ ∫_0^{1/γ_r}w 𝒦)1_S`), from the families `K₁(x)` (with one bijection for all `x`), of
`lem:unit-form-walks`(i), and of `lem:unit-second-entry`(ii), for sets `S`, `S'` corresponding near `X`, at families
integrable in the parameter in both settings. -/
theorem famTransport_sqrt {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset) (γr : ℝ)
    {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW} {ω₁ : J₁ → RWalk G.hD RW} {ω₁' : J₁' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂)
    (h₁ : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (hI₁ : ∀ j Φ, Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ) (volume.restrict (Ioc 0 γr)))
    (hI₁' : ∀ j Φ, Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • K₁' x j Φ) (volume.restrict (Ioc 0 γr)))
    (hI₂ : ∀ j Φ, Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • lfK G.hD Sset ω Γf ν Γ'f x j Φ)
      (volume.restrict (Ioc 0 (1 / γr))))
    (hI₂' : ∀ j Φ, Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • lfK G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ x j Φ)
      (volume.restrict (Ioc 0 (1 / γr)))) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₁ (lfW G.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.hD Sset ω Γf ν Γ'f x j Φ) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lfW G.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim
        (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁' x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ x j Φ) l Φ).comp
          (restrBonds Sset'))) := by
  have hw : ∀ {I₀ I₀' : Type} {ω₀ : I₀ → RWalk G.hD RW} {ω₀' : I₀' → RWalk G.hD' RW}
      {K₀ : ℝ → I₀ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
      {K₀' : ℝ → I₀' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)},
      FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₀ K₀ ω₀' K₀' →
      FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₀
        (fun x ι Φ => ((sqWeight x : ℝ) : ℂ) • K₀ x ι Φ) ω₀' (fun x ι Φ => ((sqWeight x : ℝ) : ℂ) • K₀' x ι Φ) :=
    fun h => (h.comp_left (T₃ := G.transportD)
      (fun x => ((sqWeight x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
      (fun x => ((sqWeight x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ))
      fun x g => (G.transportD_smul _ g).symm).congr
      (fun x ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
      (fun x ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
  have hA := G.famTransport_integral (hw h₁) hI₁ hI₁'
  have hB := G.famTransport_integral (hw (G.famTransportP_lfK hSs hΓ hΓ')) hI₂ hI₂'
  exact ((hA.sumElim hB).comp_right (T₁ := G.transportD) (restrBonds Sset) (restrBonds Sset')
    fun g => G.restrBonds_tr hSs g).comp_left (T₃ := G.transportD) (restrBonds Sset) (restrBonds Sset')
    fun g => G.restrBonds_tr hSs g

end WGrid

end GridMaps
end CoreLean
