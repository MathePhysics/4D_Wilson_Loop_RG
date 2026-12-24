module

public import CoreLean.GridVWOne

@[expose] public section

/-! # Cubes and one-cube families of any radius under grid maps

The enlarged cubes `□̃^a` of a good cube and of its image correspond under the grid map for every `a` with
`2(a + 1)P` below the sides of the two tori, `P = L^{m_w+n}` (`enl_img_big`, `enl_pre_big`; the lemmata `enl_img`,
`enl_pre` take `a ≤ 19`, below the bound `40P < N₀` of the setting). The walks `(□, r)` of the cubes of `𝒟` whose
regions lie in `X` correspond to those of the cubes of `𝒟'` whose regions lie in `τ(X)` (`eDrBig`), and a family of one
cube with such walks is transported when its terms correspond at the good cubes, at the quadruples related by the grid
map on `□̃^{r+9}` (`famTransport_onerBig`).
* `WGrid.enl_img_big`, `WGrid.enl_pre_big`, `WGrid.eDrBig`, `WGrid.famTransport_onerBig`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **The enlarged image cube lies in `τ(X)`** for a good cube with `□̃^a ⊆ X`, `2(a + 1)P ≤ N₀`. -/
lemma enl_img_big {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ}
    (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) (h : enl c a ⊆ G.X) :
    enl (G.cm c) a ⊆ G.τ.map '' G.X := by
  intro y hy
  have hlev := G.good_level hc
  have hsm' : 2 * (a + 1) * G.T.L ^ (G.T.mM + (c.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
    show 2 * (a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right G.S.Lpos (by omega))) hsm
  obtain ⟨x, hx, rfl⟩ := G.τ.enl_image' G.hk G.hL rfl c (by omega) a h hsm' hy
  exact ⟨x, h hx, rfl⟩

/-- **The enlarged cube lies in `X`** for a good cube whose image has `(τ□)̃^a ⊆ τ(X)`, `2(a + 1)P < N₀'`. -/
lemma enl_pre_big {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ}
    (hsm' : 2 * ((a + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    (h' : enl (G.cm c) a ⊆ G.τ.map '' G.X) : enl c a ⊆ G.X := by
  intro z hz
  have hlev := G.good_level hc
  have href := hc.2 (refSite_mem_enl c 9)
  have hci := hc.2 (ciSite_mem_enl c 9)
  have hci' := G.τ.ciSite_cubeMap (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl c (by omega) href hci
  rw [mem_enl_iff_vma] at hz
  obtain ⟨P, hP⟩ : ∃ P : ℤ, ((G.T.L ^ (G.T.mM + (c.1 : ℕ)) : ℕ) : ℤ) = P := ⟨_, rfl⟩
  have hPn : P ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
    rw [← hP]
    show ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) ≤ _
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hP0 : 0 ≤ P := by rw [← hP]; positivity
  have hP' : ((G.T'.L ^ (G.T'.mM + ((G.cm c).1 : ℕ)) : ℕ) : ℤ) = P := by
    rw [← hP]
    show ((G.S'.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ)
    rw [G.hL]
  rw [hP] at hz
  obtain ⟨A, hA⟩ : ∃ A : ℤ, ((a + 1 : ℕ) : ℤ) * P = A := ⟨_, rfl⟩
  rw [hA] at hz
  have hA0 : 0 ≤ A := by rw [← hA]; exact mul_nonneg (by positivity) hP0
  have hN' : 2 * A < (SequenceAverages.N0 G.T' : ℤ) := by
    have h1 : ((2 * ((a + 1) * G.S.L ^ (G.mw + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
      exact_mod_cast hsm'
    have h2 : ((a + 1 : ℕ) : ℤ) * P ≤ ((a + 1 : ℕ) : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hPn (by positivity)
    rw [← hA]
    push_cast at h1 h2 ⊢
    linarith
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
  rw [vma_ofs_sub _ w hs ν, hP', hA]
  obtain ⟨h1, h2⟩ := hw ν
  constructor <;> omega

/-- **The bijection of the cubes whose walks of the radius `r` lie in the regions**, `2(r + 10)P` below the sides. -/
def eDrBig (RW r : ℕ) (hr : r ≤ RW) (hsm : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((r + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') :
    {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} // (G.ω1r RW r hr q).X ⊆ G.X} ≃
      {q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} //
        (G.ω1r' RW r hr q').X ⊆ G.τ.map '' G.X} where
  toFun q := ⟨⟨G.cm q.1.1, (G.cm_good (G.goodDr q)).1⟩, by
    rw [ω1r'_X]
    exact G.enl_img_big (G.goodDr q) hsm (by rw [← G.ω1r_X RW r hr q.1]; exact q.2)⟩
  invFun q' := ⟨⟨G.preC q'.1.1, (G.preC_spec (G.goodDr' q')).2.1⟩, by
    rw [ω1r_X]
    refine G.enl_pre_big (G.preC_spec (G.goodDr' q')).2 hsm' ?_
    rw [(G.preC_spec (G.goodDr' q')).1, ← G.ω1r'_X RW r hr q'.1]
    exact q'.2⟩
  left_inv q := Subtype.ext (Subtype.ext (G.preC_cm (G.goodDr q)))
  right_inv q' := Subtype.ext (Subtype.ext (G.preC_spec (G.goodDr' q')).1)

/-- **`eq:walk-locality` for a family of one cube** on the walks `(□, r)` of any radius `r` with `2(r + 10)P` below the
sides of the tori, from the identity of its terms at the good cubes with `CubeOK`, at the quadruples which agree with
the transported quadruple on `□̃^{r+9}`. -/
theorem famTransport_onerBig {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW r : ℕ) (hr : r ≤ RW) (hsm : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((r + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    (K : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N → E₁ →L[ℂ] E₂)
    (K' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      E₁' →L[ℂ] E₂')
    (hK : ∀ q q', q'.1 = G.cm q.1 → ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      G.CubeOK Φ.U Φ'.U q.1 → G.Good q.1 → enl q.1 (r + 9) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q.1 (r + 9)) Φ →
      G.τ.QuadCorr (enl q.1 (r + 9)) Φ Φ' → ∀ f,
        K' q' Φ' (T₁ f) = T₂ (K q Φ f)) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW r hr) K (G.ω1r' RW r hr) K' := by
  refine ⟨G.eDrBig RW r hr hsm hsm', fun ι => ⟨rfl, fun Φ Φ' hΦ hEq f => ?_⟩⟩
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
      (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
    rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
  have e := G.ω1r_X RW r hr ι.1
  have hsub : enl ι.1.1 (r + 9) ⊆ G.X := by rw [← e]; exact ι.2
  rw [e] at hEq hΦ
  exact hK ι.1 _ rfl Φ Φ' hok (G.goodDr ι) hsub hΦ hEq f

end WGrid

end GridMaps
end CoreLean
