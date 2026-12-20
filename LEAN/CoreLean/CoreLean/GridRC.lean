import CoreLean.GridLink
import CoreLean.SBW60
import CoreLean.WalkProdIdx

/-! # `eq:walk-locality` for the family of `R_C`

`lem:walk-locality` (core l. 11060–11094), the family of `R_C` of `lem:scalar-block-inverse-walks` (l. 9944): the
families `𝒜 = Q'G_a` and `𝒢 = G_a` of `sup_src_families` are transported by `famTransport_supDQ` and `famTransport_supD`
(`famTransport_supKA`, `famTransport_supKG`); with the one-cube families `𝒬_□`, `ℰ_□` (walks `(□, 0)`) and `𝒵_□`,
`𝒵'_□` (walks `(□, 2)`), the products of `rc_family` with their restrictions `1_{χ_□ = 0}`, `1_{h_□ ≠ 0}`, `1_{χ_□ ≠ 0}`
are transported by `FamTransport.prod3R` and `FamTransport.prod2R`, the restrictions by `optR_Yout`, `optR_Yh`, `optR_Yin`
and the links by `linked_corr`; the union of the four families is the family `rcWalk`, `sbiR` of `R_C`
(`famTransport_rc`).
* `cat3_X`, `cat2_X`, `GridMap.cen_fixed_iff`, `WGrid.walk1_image`, `WGrid.detB_iff`, `WGrid.PB_transport`, `WGrid.piL_transport`, `WGrid.famTransport_supKA`, `WGrid.famTransport_supKG`,
  `WGrid.famTransport_rc`, `WGrid.famTransport_sbi`, `WGrid.famTransport_prodW`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SmallFieldBlocks

variable {N : ℕ}

section Cat

variable {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R} {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))}
  {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {RW : ℕ}

lemma cat3_X {I0 I1 I2 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW} {ω2 : I2 → RWalk hD₀ RW}
    (j : Lk3 ω0 ω1 ω2) : (cat3 j).X = (ω0 (j.1 0)).X ∪ ((ω1 (j.1 1)).X ∪ (ω2 (j.1 2)).X) := by
  unfold cat3
  rw [RWalk.append_X, RWalk.compose_X]
  rfl

lemma cat2_X {I0 I1 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW} (j : Lk2 ω0 ω1) :
    (cat2 j).X = (ω0 (j.1 0)).X ∪ (ω1 (j.1 1)).X :=
  RWalk.compose_X _

end Cat

section Centres

/-- **A grid map keeps the block centres**: a site of `X` is the centre of its block of the level `j` iff its image is. -/
theorem GridMap.cen_fixed_iff {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {j : ℕ} (hjM : S.L ^ j ∣ S.L ^ (S.mM + n + 1)) (hjN : S.L ^ j ∣ SequenceAverages.N0 S)
    (hjN' : S.L ^ j ∣ SequenceAverages.N0 S') (hh : 2 * (Blocks.half S.L j : ℤ) < (SequenceAverages.N0 S : ℤ))
    (hh' : 2 * (Blocks.half S.L j : ℤ) < (SequenceAverages.N0 S' : ℤ)) (hodd : 2 * Blocks.half S.L j + 1 = S.L ^ j)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) :
    Blocks.cen S.L j x = x ↔ Blocks.cen S.L j (τ.map x) = τ.map x := by
  -- the offsets of the centres of `x` and of `τx` agree
  have key : ∀ μ, ∃ t : ℤ, -(Blocks.half S.L j : ℤ) ≤ t ∧ t ≤ (Blocks.half S.L j : ℤ) ∧
      Blocks.cen S.L j x μ = x μ + (t : ZMod (SequenceAverages.N0 S)) ∧
      Blocks.cen S.L j (τ.map x) μ = τ.map x μ + (t : ZMod (SequenceAverages.N0 S')) := fun μ => by
    have hmod := τ.val_modEq hjM hjN hjN' hx μ
    have hr : ((τ.map x μ).val + Blocks.half S.L j) % S.L ^ j = ((x μ).val + Blocks.half S.L j) % S.L ^ j := by
      have h1 : (((τ.map x μ).val + Blocks.half S.L j : ℕ) : ℤ) ≡ (((x μ).val + Blocks.half S.L j : ℕ) : ℤ)
          [ZMOD (S.L ^ j : ℕ)] := by
        push_cast
        exact Int.ModEq.add_right _ hmod
      exact Int.natCast_modEq_iff.1 h1
    obtain ⟨r, hrd⟩ : ∃ r, r = ((x μ).val + Blocks.half S.L j) % S.L ^ j := ⟨_, rfl⟩
    have hrlt : r < S.L ^ j := by rw [hrd]; exact Nat.mod_lt _ (by rw [← hodd]; omega)
    have hr2 : r ≤ 2 * Blocks.half S.L j := by rw [← hodd] at hrlt; omega
    refine ⟨(Blocks.half S.L j : ℤ) - (r : ℤ), by omega, by omega, ?_, ?_⟩
    · show Blocks.cen1 S.L j (x μ) = _
      rw [cen1_eq_add, ← hrd]
      push_cast
      ring
    · show Blocks.cen1 S.L j (τ.map x μ) = _
      rw [cen1_eq_add, hr, ← hrd]
      push_cast
      ring
  -- an offset which vanishes in one torus vanishes in the other
  have hz : ∀ {m : ℕ} [NeZero m] (t : ℤ), -(Blocks.half S.L j : ℤ) ≤ t → t ≤ (Blocks.half S.L j : ℤ) →
      2 * (Blocks.half S.L j : ℤ) < (m : ℤ) → ((t : ZMod m) = 0 ↔ t = 0) := fun t h1 h2 hm => by
    constructor
    · intro h0
      have := congrArg ZMod.valMinAbs h0
      rwa [Blocks.valMinAbs_intCast (by omega) (by omega), ZMod.valMinAbs_zero] at this
    · rintro rfl
      simp
  constructor
  · intro h
    funext μ
    obtain ⟨t, h1, h2, hc, hc'⟩ := key μ
    have h0 : (t : ZMod (SequenceAverages.N0 S)) = 0 := by
      have := congrFun h μ
      rw [hc] at this
      simpa using this
    rw [hc', (hz t h1 h2 hh').2 ((hz t h1 h2 hh).1 h0)]
    simp
  · intro h
    funext μ
    obtain ⟨t, h1, h2, hc, hc'⟩ := key μ
    have h0 : (t : ZMod (SequenceAverages.N0 S')) = 0 := by
      have := congrFun h μ
      rw [hc'] at this
      simpa using this
    rw [hc, (hz t h1 h2 hh).2 ((hz t h1 h2 hh').1 h0)]
    simp

end Centres

namespace WGrid

variable (G : WGrid)

/-- The image of a walk `(□, r)` is the walk `(τ□, r)`; the cube is good if the walk lies in `X`. -/
lemma walk1_image {RW r : ℕ} {hr : r ≤ RW}
    {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}}
    {q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}}
    (hX : (cubeWalk G.hD RW r hr q).X ⊆ G.X) (h : WalkImage G.τ G.hk (cubeWalk G.hD RW r hr q) (cubeWalk G.hD' RW r hr q')) :
    q'.1 = G.cm q.1 ∧ G.Good q.1 := by
  refine ⟨?_, q.2, fun x hx => hX ?_⟩
  · have h1 : [(q'.1, r)] = [(G.cm q.1, r)] := h
    simpa using h1
  · show x ∈ ⋃ c ∈ [(q.1, r)], enl c.1 (c.2 + 9)
    exact Set.mem_iUnion₂.mpr ⟨(q.1, r), List.mem_singleton_self _, enl_mono q.1 (by omega) hx⟩


/-- **The points of `𝐁` are carried by `τ`** at every site of `X`. -/
lemma detB_iff {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    x ∈ detB G.T.toDomSeq ↔ G.τ.map x ∈ detB G.T'.toDomSeq :=
  G.mem_detB_iff hx

/-- **`P_𝐁` under the transport on `X`.** -/
lemma PB_transport [NeZero N] (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    PB G.T' N (G.τ.transportL G.X f) = G.τ.transportL G.X (PB G.T N f) := by
  classical
  funext y
  rw [PB_apply]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX, PB_apply]
    by_cases hb : x ∈ detB G.T.toDomSeq
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((G.detB_iff hxX).1 hb)), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((G.detB_iff hxX).2 h)),
        ite_eq_right_of_eq_false _ _ (eq_false hb)]
  · rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem _ hy, ite_self]


/-- **`eq:walk-locality` for a product of two families** (`lem:walk-expansion-product`(i)), on the regions `X(ω)`. -/
theorem famTransport_prodW {E₁ E₂ E₃ E₁' E₂' E₃' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃'] [NormedSpace ℂ E₃']
    {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {RW : ℕ} {I I' J J' : Type*} {ω : I → RWalk G.hD RW} {K : I → Quad G.T N → E₂ →L[ℂ] E₃}
    {ω₁ : I' → RWalk G.hD' RW} {K₁ : I' → Quad G.T' N → E₂' →L[ℂ] E₃'} {ν : J → RWalk G.hD RW}
    {L : J → Quad G.T N → E₁ →L[ℂ] E₂} {ν₁ : J' → RWalk G.hD' RW} {L₁ : J' → Quad G.T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport G.τ G.hk T₂ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω₁ K₁)
    (h' : FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν L ν₁ L₁) :
    FamTransport G.τ G.hk T₁ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (prodW ω ν) (prodK K L) (prodW ω₁ ν₁)
      (prodK K₁ L₁) :=
  FamTransport.product h h' _ (prodW_cubes ω ν) _ (prodW_cubes ω₁ ν₁) (prodW_X ω ν) (prodW_X ω₁ ν₁)
    (fun _ h => h) (fun _ h => h) fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂


/-- **`π` under the transport on `X`.** -/
lemma piL_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    piL hG G.T' (G.τ.transportL G.X f) = G.τ.transportL G.X (piL hG G.T f) := by
  classical
  have hF0 : ∀ {m : ℕ} [NeZero m] (g : Site m → Matrix (Fin N) (Fin N) ℂ) (y : Site m),
      SequenceOperators.piF0 hG Set.univ g y = piProj hG (g y) := fun g y => by
    show (Set.univ : Set (Site _)).indicator (fun x => piProj hG (g x)) y = _
    rw [Set.indicator_of_mem (Set.mem_univ y)]
  funext y
  show SequenceOperators.piF0 hG Set.univ (G.τ.transportL G.X f) y =
    G.τ.transportL G.X (SequenceOperators.piF0 hG Set.univ f) y
  rw [hF0]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX, hF0]
  · rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem _ hy, piProj_zero]

variable [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)

/-- **`eq:walk-locality` for the family `a₀²Q'G'_ω` of `𝒜 = Q'G_a`.** -/
theorem famTransport_supKA :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW) (supKA G.hme G.heM G.hD) (supWalk G.hD' RW)
      (supKA G.hme G.heM' G.hD') :=
  (G.famTransport_supDQ 𝔔 RW none true false).congr (fun j Φ => by simp [supFac, diffSel]; rfl)
    (fun j Φ => by simp [supFac, diffSel]; rfl)

/-- **`eq:walk-locality` for the family `a₀²G'_ω` of `𝒢 = G_a`.** -/
theorem famTransport_supKG :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW) (supKG G.hme G.heM G.hD) (supWalk G.hD' RW)
      (supKG G.hme G.heM' G.hD') :=
  (G.famTransport_supD 𝔔 RW none).congr (fun j Φ => by simp [supFac, diffSel]; rfl) (fun j Φ => by simp [supFac, diffSel]; rfl)


/-- **`eq:walk-locality` for the family of `R_C`** (`rc_family`), for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`: the union of the
products `-(1_{Y₀}𝒜𝒢𝒬_□1_{Y₃})`, `1_{χ_□}𝒜𝒢𝒵_□`, `1_{χ_□}𝒜𝒵'_□` and of `-ℰ_□`. -/
theorem famTransport_rc {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X)
      (rcWalk (ωA := supWalk G.hD RW) (ωG := supWalk G.hD RW) (ωQ := cubeWalk G.hD RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD RW 2 hRW) (ωZ2 := cubeWalk G.hD RW 2 hRW) (cubeWalk G.hD RW 0 (Nat.zero_le _)))
      (sbiR hG G.hme G.heM G.hD (supKA G.hme G.heM G.hD) (supKG G.hme G.heM G.hD))
      (rcWalk (ωA := supWalk G.hD' RW) (ωG := supWalk G.hD' RW) (ωQ := cubeWalk G.hD' RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD' RW 2 hRW) (ωZ2 := cubeWalk G.hD' RW 2 hRW) (cubeWalk G.hD' RW 0 (Nat.zero_le _)))
      (sbiR hG G.hme G.heM' G.hD' (supKA G.hme G.heM' G.hD') (supKG G.hme G.heM' G.hD')) := by
  have hA := G.famTransport_supKA 𝔔 RW
  have hGt := G.famTransport_supKG 𝔔 RW
  obtain ⟨-, hQ, hE⟩ := G.famTransport_sbiIQE hG 𝔔 RW
  obtain ⟨hZ1, hZ2⟩ := G.famTransport_sbiZ hG hρd 𝔔 RW hRW
  -- the links of walks in `X` and of their images
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  -- the restrictions of a cube of the last factor
  have hY : ∀ {r : ℕ} {hr : r ≤ RW} (Y Y' : Cube G.T G.hM G.hR → Option (Set (Bp G.T)))
      (Yp : Cube G.T' G.hM' G.hR' → Option (Set (Bp G.T')))
      (hYt : ∀ q, G.Good q → ∀ f, optR G.T' N (Yp (G.cm q)) (G.τ.transportL G.X f) =
        G.τ.transportL G.X (optR G.T N (Y q) f))
      (Yp' : Cube G.T' G.hM' G.hR' → Option (Set (Bp G.T')))
      (hYt' : ∀ q, G.Good q → ∀ f, optR G.T' N (Yp' (G.cm q)) (G.τ.transportL G.X f) =
        G.τ.transportL G.X (optR G.T N (Y' q) f)) (i i'),
      (cubeWalk G.hD RW r hr i).X ⊆ G.X → WalkImage G.τ G.hk (cubeWalk G.hD RW r hr i) (cubeWalk G.hD' RW r hr i') →
      ∀ g, optR G.T' N (Yp i'.1) (G.τ.transportL G.X g) = G.τ.transportL G.X (optR G.T N (Y i.1) g) ∧
        optR G.T' N (Yp' i'.1) (G.τ.transportL G.X g) = G.τ.transportL G.X (optR G.T N (Y' i.1) g) :=
    fun Y Y' Yp hYt Yp' hYt' i i' hX h g => by
      obtain ⟨he, hg⟩ := G.walk1_image hX h
      rw [he]
      exact ⟨hYt i.1 hg g, hYt' i.1 hg g⟩
  have hnone : ∀ q, G.Good q → ∀ f, optR G.T' N (none : Option (Set (Bp G.T'))) (G.τ.transportL (N := N) G.X f) =
      G.τ.transportL G.X (optR G.T N (none : Option (Set (Bp G.T))) f) := fun _ _ f => rfl
  -- the three products
  have h1 := FamTransport.prod3R hA hGt hQ (fun i => optR G.T N (Yout i.1)) (fun i => optR G.T N (Yh G.hD i.1))
    (fun i => optR G.T' N (Yout i.1)) (fun i => optR G.T' N (Yh G.hD' i.1))
    (hY Yout (Yh G.hD) Yout (fun q hq f => G.optR_Yout hq f) (Yh G.hD') (fun q hq f => G.optR_Yh hq f))
    cat3 cat3_cubes cat3 cat3_cubes cat3_X cat3_X (fun _ h => h) (fun _ h => h) (fun _ h => h) hl hl
  have h2 := FamTransport.prod3R hA hGt hZ1 (fun i => optR G.T N (Yin i.1)) (fun _ => optR G.T N none)
    (fun i => optR G.T' N (Yin i.1)) (fun _ => optR G.T' N none)
    (hY Yin (fun _ => none) Yin (fun q hq f => G.optR_Yin hq f) (fun _ => none) hnone)
    cat3 cat3_cubes cat3 cat3_cubes cat3_X cat3_X (fun _ h => h) (fun _ h => h) (fun _ h => h) hl hl
  have h3 := FamTransport.prod2R hA hZ2 (fun i => optR G.T N (Yin i.1)) (fun _ => optR G.T N none)
    (fun i => optR G.T' N (Yin i.1)) (fun _ => optR G.T' N none)
    (hY Yin (fun _ => none) Yin (fun q hq f => G.optR_Yin hq f) (fun _ => none) hnone)
    cat2 cat2_cubes cat2 cat2_cubes cat2_X cat2_X (fun _ h => h) (fun _ h => h) hl
  -- the signs
  have hneg : ∀ g, (-ContinuousLinearMap.id ℂ _) (G.τ.transportL (N := N) G.X g) =
      G.τ.transportL G.X ((-ContinuousLinearMap.id ℂ _) g) := fun g => by
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have h1n := (h1.comp_left (-ContinuousLinearMap.id ℂ _) (-ContinuousLinearMap.id ℂ _) hneg).congr
    (K₂ := fun j Φ => -prod3op (Yout (Subtype.val (j.1 2))) (Yh G.hD (Subtype.val (j.1 2))) (supKA G.hme G.heM G.hD (j.1 0) Φ)
      (supKG G.hme G.heM G.hD (j.1 1) Φ)
      (oneCubeT (hD := G.hD) (fun q _ U => Q1op hG G.hM G.hR G.hme G.heM G.hD q U) (Subtype.val (j.1 2)) Φ))
    (K₂' := fun j Φ => -prod3op (Yout (Subtype.val (j.1 2))) (Yh G.hD' (Subtype.val (j.1 2)))
      (supKA G.hme G.heM' G.hD' (j.1 0) Φ) (supKG G.hme G.heM' G.hD' (j.1 1) Φ)
      (oneCubeT (hD := G.hD') (fun q _ U => Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' q U) (Subtype.val (j.1 2)) Φ))
    (fun j Φ => by ext f x; simp [prod3op]) (fun j Φ => by ext f x; simp [prod3op])
  have h4n := (hE.comp_left (-ContinuousLinearMap.id ℂ _) (-ContinuousLinearMap.id ℂ _) hneg).congr
    (K₂ := fun q Φ => -oneCubeT (hD := G.hD) (fun q _ U => Ecomm hG G.hM G.hR G.hme G.heM G.hD q U) q.1 Φ)
    (K₂' := fun q Φ => -oneCubeT (hD := G.hD') (fun q _ U => Ecomm hG G.hM' G.hR' G.hme G.heM' G.hD' q U) q.1 Φ)
    (fun q Φ => by ext f x; simp) (fun q Φ => by ext f x; simp)
  exact ((h1n.sumElim h2).sumElim h3).sumElim h4n


/-- **`eq:walk-locality` for the family of the block inverse** (`sbi_family`), for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`: the
union of `𝓘_□` and of the products of `𝓘_□` with the chains of `R_C`, composed with `P_𝐁`. -/
theorem famTransport_sbi {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X)
      (sbiWalk G.hD (ωA := supWalk G.hD RW) (ωG := supWalk G.hD RW) (ωQ := cubeWalk G.hD RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD RW 2 hRW) (ωZ2 := cubeWalk G.hD RW 2 hRW) (cubeWalk G.hD RW 0 (Nat.zero_le _))
        (cubeWalk G.hD RW 0 (Nat.zero_le _)))
      (sbiOp hG G.hme G.heM G.hD (supKA G.hme G.heM G.hD) (supKG G.hme G.heM G.hD))
      (sbiWalk G.hD' (ωA := supWalk G.hD' RW) (ωG := supWalk G.hD' RW) (ωQ := cubeWalk G.hD' RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD' RW 2 hRW) (ωZ2 := cubeWalk G.hD' RW 2 hRW) (cubeWalk G.hD' RW 0 (Nat.zero_le _))
        (cubeWalk G.hD' RW 0 (Nat.zero_le _)))
      (sbiOp hG G.hme G.heM' G.hD' (supKA G.hme G.heM' G.hD') (supKG G.hme G.heM' G.hD')) := by
  have hR := G.famTransport_rc 𝔔 RW hG hρd hRW
  obtain ⟨hI, -, -⟩ := G.famTransport_sbiIQE hG 𝔔 RW
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  -- the series `Σ R_C^n`
  have hS := FamTransport.chains hR (sbiChainWalk G.hD _) (fun _ => rfl) (sbiChainWalk G.hD' _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  -- the product with `𝓘_□`
  have hP := FamTransport.product hI hS (fun q => RWalk.compose q.2) (fun _ => rfl) (fun q => RWalk.compose q.2)
    (fun _ => rfl) (fun q => RWalk.compose_X q.2) (fun q => RWalk.compose_X q.2) (fun _ h => h) (fun _ h => h) hl
  -- the union, composed with `P_𝐁`
  exact (hI.sumElim hP).comp_right (PB G.T N) (PB G.T' N) fun g => G.PB_transport g

end WGrid

end GridMaps
end CoreLean
