module

public import CoreLean.P3B1
public import CoreLean.LABadFn
public import CoreLean.LAJRD4
public import CoreLean.LAWpp1
public import CoreLean.PairTerms12

@[expose] public section

/-! # The principal admissible transformation of corresponding cube charts under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the gauge `w''` of a cube chart, the admissible
transformation of the configuration of the cube relative to `id` (`principalAdmissibleTransformation`, the transports
`.mean`), is carried by the grid map. In the settings `A`, `A'` of the charts (the reblockings of the minimal sequences
of corresponding sets), for configurations `W`, `W'` which agree at corresponding sites of a box about a site `x` of
`X̂`, the transformation of `W'` at `τ(x)` is that of `W` at `x`:
* the determining block of `x` is `(J, c)` with `c` within `L^J` of `x`, and that of `τ(x)` is `(J, τ(c))` (`Γ_map_iff`,
  `Δy_map_iff`, `determiningBlockOfFine_eq`);
* the transformation is the axial representative `rep` on the chain of the parents of `x`, with the top value the inverse
  of the accumulated site factor at `c` and the transports from the parents (`admissibleBlockRepresentativeWith`); at the
  trivial base the reference transports are `id` (`transportFromParent_oneC`);
* the parents of corresponding sites correspond: a site `y` of the level `j` is `y = (parent y) ↑ + o` with an offset `o`
  of the block, and the fine site of `parent y` is that of `y` shifted by `−(2h + 1)^j o`, so its image is the fine site
  of the parent of the corresponding site (`parentCoordinate_eq_ofs`, `upN_ofs`, `GridMap.map_ofs`, `inLat_ofs_iff`,
  `parent_of_child`, `parentCoordinate_child`);
* the transports from the parents agree (`Mpow_agree₂`, `trans_agree₂`) and so do the top values
  (`factorDataWith_agree₂`).
* `determiningBlock_map`: the determining blocks of `x` and `τ(x)` have the same scale, and the fine site of the point of
  the second is the image of that of the first.
* `offP_cast`, `admissibleTransformationWith_map`, `principalAdmissibleTransformation_map`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative LevelsBridge RelativeAverage AxialReference RetainedInteriorParentChain

variable {N : ℕ}

/-- The offsets of a point of a block and of its cast to an equal block size agree. -/
lemma offP_cast {h h' : ℕ} (hh : h = h') (q : Pts h) : offP h' (cast (congrArg Pts hh) q) = offP h q := by
  subst hh
  rfl

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : m₁ ≤ mc)

local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁
  (retained_base_cells hm₁)

/-- **The determining block of the image of a site is the image of its determining block**: for a site `x` of `X̂`
whose box of the radius `(2h + 1)^m` lies in `X̂`, the determining blocks of `x` in `A` and of `τ(x)` in `A'` have the
same scale, and the fine site of the point of the second is the image of that of the first (`Γ_map_iff`,
`Δy_map_iff`, `determiningBlockOfFine_eq`; the point lies within `(2h + 1)^J` of `x`, `fine_near`). -/
theorem determiningBlock_map
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ G.X)
    (hR : (((2 * hS G.T + 1) ^ m : ℕ) : ℤ) ≤ (R : ℤ)) :
    (determiningBlockOfFine (A') (G.τ.map x)).val.1 = (determiningBlockOfFine (A) x).val.1 ∧
      crd (A') 0 (determiningBlockOfFine (A') (G.τ.map x)).val.2 =
        G.τ.map (crd (A) 0 (determiningBlockOfFine (A) x).val.2) := by
  have hR0 : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg _
  have hL : (A).L = 2 * hS G.T + 1 := by
    show G.T.L = 2 * ((G.T.L - 1) / 2) + 1
    obtain ⟨r, hr⟩ := G.T.L_odd
    omega
  have hxX : x ∈ G.X := by
    have hb := hbox 0 fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0
    rwa [GridMaps.ofs_zero] at hb
  have hxp : (A).ef x ∈ (A).Δy (determiningBlockOfFine (A) x).val := mem_determiningBlockOfFine (A) x
  generalize hpdef : determiningBlockOfFine (A) x = p at hxp
  obtain ⟨⟨J, c⟩, hJk, hΓ⟩ := p
  have hcT : c ∈ (A).TL 0 := SFBounds.T_zero_of_mem (A) hΓ.1.2
  have hJm : J ≤ m := by
    by_contra hc
    have hcΩ : c ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω J := hΓ.1.1
    rw [minimalSeq_Ω_of_lt hm hmc (by omega)] at hcΩ
    exact hcΩ
  have hefxp : (A).ef (crd (A) 0 c) = c := CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 (A) hcT
  have hnear : ‖(A).ef x - (A).ef (crd (A) 0 c)‖ ≤
      (((2 * hS G.T + 1) ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by
    have h1 : (A).ef x ∈ cell (sp (A).L (A).k J) c := hxp.1
    rw [mem_cell, ← hefxp] at h1
    have hsp : sp (A).L (A).k J = (((A).L ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by
      have e := WalkFamilies.sp_eq_a0 (S := A) J
      push_cast at e ⊢
      exact e
    have hLJ : (((A).L ^ J : ℕ) : ℝ) = (((2 * hS G.T + 1) ^ J : ℕ) : ℝ) := by rw [hL]
    rw [hsp, hLJ] at h1
    have ha := CoreLean.SequenceAverages.a0_pos (A)
    have h2 : 0 ≤ (((2 * hS G.T + 1) ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by positivity
    linarith only [h1, h2]
  obtain ⟨hxe, hwJ⟩ := fine_near (A) hnear
  obtain ⟨wJ, hxe', hwJ'⟩ : ∃ w : Fin 4 → ℤ, x = ofs (crd (A) 0 c : Site (SequenceAverages.N0 G.T)) w ∧
      ∀ ν, |w ν| ≤ (((2 * hS G.T + 1) ^ J : ℕ) : ℤ) := ⟨_, hxe, hwJ⟩
  have hxpo : (crd (A) 0 c : Site (SequenceAverages.N0 G.T)) = ofs x (-wJ) := by
    conv_lhs => rw [← GridMaps.ofs_zero (crd (A) 0 c : Site (SequenceAverages.N0 G.T))]
    rw [show (0 : Fin 4 → ℤ) = wJ + -wJ by abel, ← ofs_ofs, ← hxe']
    rfl
  have hPJ : (((2 * hS G.T + 1) ^ J : ℕ) : ℤ) ≤ (((2 * hS G.T + 1) ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hJm
  have hxpX : (crd (A) 0 c : Site (SequenceAverages.N0 G.T)) ∈ G.X := by
    rw [hxpo]
    refine hbox _ fun i => ?_
    rw [Pi.neg_apply, abs_neg]
    have := hwJ' i
    omega
  have hΓ' : (A').ef (G.τ.map (crd (A) 0 c)) ∈ (A').Γ J :=
    (G.Γ_map_iff hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hxpX J).1 (by rw [hefxp]; exact hΓ)
  have hJk' : J ≤ (A').k := by rw [show (A').k = (A).k from G.hk]; exact hJk
  have hxp' : (A').ef (G.τ.map x) ∈ (A').Δy (J, (A').ef (G.τ.map (crd (A) 0 c))) :=
    (G.Δy_map_iff hm hm' hmc hmc' Z Z' hm₁ hxX hxpX J).1 (by rw [hefxp]; exact hxp)
  have hdet' : determiningBlockOfFine (A') (G.τ.map x) = ⟨(J, (A').ef (G.τ.map (crd (A) 0 c))), hJk', hΓ'⟩ :=
    determiningBlockOfFine_eq (A') _ _ hxp'
  rw [hdet']
  exact ⟨rfl, SequenceAverages.crd_zero_emb (A') _⟩

variable [G.DirFixed]

/-- **The admissible transformation at the trivial base is carried by the grid map** (see the module
documentation), for any logarithm in the site factors. -/
theorem admissibleTransformationWith_map [NeZero N]
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1)
    (W : Config N (SequenceAverages.N0 (A))) (W' : Config N (SequenceAverages.N0 (A')))
    (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs x w ∈ G.X ∧ ∀ ν, W' ν (G.τ.map (ofs x w)) = W ν (ofs x w))
    (hRtop : ∀ j ≤ m, (((2 * hS G.T + 1) ^ j : ℕ) : ℤ) + (fdRad (hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRchain : ∀ j < m, (((2 * hS G.T + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS G.T) j (4 * hS G.T + 1) : ℤ) ≤ (R : ℤ))
    (hRN : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    admissibleTransformationWith (A') .mean log oneC W' (G.τ.map x) =
      admissibleTransformationWith (A) .mean log oneC W x := by
  classical
  have hRtop' : ∀ j ≤ m, (((2 * hS (A) + 1) ^ j : ℕ) : ℤ) + (fdRad (hS (A)) j 0 : ℤ) ≤ (R : ℤ) := hRtop
  have hRchain' : ∀ j < m, (((2 * hS (A) + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS (A)) j (4 * hS (A) + 1) : ℤ) ≤ (R : ℤ) := hRchain
  clear hRtop hRchain
  set h := hS (A) with hhdef
  have hhh : hS (A') = hS (A) := G.hS_eq
  have hk : (A').k = (A).k := G.hk
  have hR0 : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg _
  have hL : (A).L = 2 * h + 1 := by
    show G.T.L = 2 * ((G.T.L - 1) / 2) + 1
    have hodd := G.T.L_odd
    obtain ⟨r, hr⟩ := hodd
    omega
  -- the boxes about the sites at the offsets `w` from `x`
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) :=
    fun w hw => ⟨fun i => by have := hw i; omega, fun i => by have := hw i; omega⟩
  have hxX : x ∈ G.X := by
    have hb := (hbox 0 fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0).1
    rwa [GridMaps.ofs_zero] at hb
  have hmapw : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → G.τ.map (ofs x w) = ofs (G.τ.map x) w :=
    fun w hw => G.map_ofs₁ hxX (hbox w hw).1 (hsmall w hw).1 (hsmall w hw).2
  -- configurations agreeing about a site at an offset `w₀` from `x`
  have hagree : ∀ (w₀ : Fin 4 → ℤ) (r : ℕ), (∀ i, |w₀ i| + (r : ℤ) ≤ (R : ℤ)) →
      AgreeOn W W' (ofs x w₀) (G.τ.map (ofs x w₀)) r := by
    intro w₀ r hw
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg _
    have hw0 : ∀ i, |w₀ i| ≤ (R : ℤ) := fun i => by have := hw i; linarith only [this, hr0]
    have hw00 := hw 0
    have ha00 := abs_nonneg (w₀ 0)
    refine G.agreeOn_of_box (hbox w₀ hw0).1 (fun u hu => ?_) (by linarith only [hw00, ha00, hRN])
      (by linarith only [hw00, ha00, hRN'])
    rw [ofs_ofs]
    refine hbox (w₀ + u) fun i => ?_
    rw [Pi.add_apply]
    have := abs_add_le (w₀ i) (u i)
    have := hw i
    have := hu i
    omega
  -- the determining block of `x` and its point
  have hxp : (A).ef x ∈ (A).Δy (determiningBlockOfFine (A) x).val := mem_determiningBlockOfFine (A) x
  generalize hpdef : determiningBlockOfFine (A) x = p at hxp
  obtain ⟨⟨J, c⟩, hJk, hΓ⟩ := p
  have hcT : c ∈ (A).TL 0 := SFBounds.T_zero_of_mem (A) hΓ.1.2
  have hJm : J ≤ m := by
    by_contra hc
    have hcΩ : c ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω J := hΓ.1.1
    rw [minimalSeq_Ω_of_lt hm hmc (by omega)] at hcΩ
    exact hcΩ
  set xp : Site (SequenceAverages.N0 G.T) := crd (A) 0 c with hxpdef
  have hefxp : (A).ef xp = c := CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 (A) hcT
  -- `x` lies within `L^J` of the point `xp`
  have hnear : ‖(A).ef x - (A).ef xp‖ ≤ (((2 * h + 1) ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by
    have h1 : (A).ef x ∈ cell (sp (A).L (A).k J) c := hxp.1
    rw [mem_cell, ← hefxp] at h1
    have hsp : sp (A).L (A).k J = (((A).L ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by
      have e := WalkFamilies.sp_eq_a0 (S := A) J
      push_cast at e ⊢
      exact e
    have hLJ : (((A).L ^ J : ℕ) : ℝ) = (((2 * h + 1) ^ J : ℕ) : ℝ) := by rw [hL]
    rw [hsp, hLJ] at h1
    have ha := CoreLean.SequenceAverages.a0_pos (A)
    have h2 : 0 ≤ (((2 * h + 1) ^ J : ℕ) : ℝ) * SequenceAverages.a0 (A) := by positivity
    linarith only [h1, h2]
  obtain ⟨hxe, hwJ⟩ := fine_near (A) hnear
  obtain ⟨wJ, hxe', hwJ⟩ : ∃ w : Fin 4 → ℤ, x = ofs xp w ∧ ∀ ν, |w ν| ≤ (((2 * h + 1) ^ J : ℕ) : ℤ) :=
    ⟨_, hxe, hwJ⟩
  have hxpo : xp = ofs x (-wJ) := by
    conv_lhs => rw [← GridMaps.ofs_zero xp]
    rw [show (0 : Fin 4 → ℤ) = wJ + -wJ by abel, ← ofs_ofs, ← hxe']
  have hwJR : ∀ i, |(-wJ) i| ≤ (((2 * h + 1) ^ J : ℕ) : ℤ) := fun i => by
    rw [Pi.neg_apply, abs_neg]; exact hwJ i
  have htopR := hRtop' J hJm
  have hfd0 : (0 : ℤ) ≤ (fdRad h J 0 : ℤ) := Int.natCast_nonneg _
  have hxpX : xp ∈ G.X := by
    rw [hxpo]; exact (hbox _ fun i => by have := hwJR i; omega).1
  -- the determining block of `τ(x)`
  have hΓ' : (A').ef (G.τ.map xp) ∈ (A').Γ J :=
    (G.Γ_map_iff hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hxpX J).1 (by rw [hefxp]; exact hΓ)
  have hJk' : J ≤ (A').k := by rw [hk]; exact hJk
  set p' : BPt (A') := ⟨(J, (A').ef (G.τ.map xp)), hJk', hΓ'⟩ with hp'def
  have hxp' : (A').ef (G.τ.map x) ∈ (A').Δy p'.val :=
    (G.Δy_map_iff hm hm' hmc hmc' Z Z' hm₁ hxX hxpX J).1 (by rw [hefxp]; exact hxp)
  have hdet' : determiningBlockOfFine (A') (G.τ.map x) = p' := determiningBlockOfFine_eq (A') _ p' hxp'
  -- the top values
  have hlatJ : InLat G.T.L J xp := by
    have h1 := (inLat_iff (A).Lpos (SequenceAverages.N0_eq (A)) (j := J) xp).2
      (by have h2 := hΓ.1.2; rw [← hefxp] at h2; exact h2)
    exact h1
  have hlatJ' : InLat G.T'.L J (G.τ.map xp) := by
    have := (G.inLat_ofs_iff (j := J) (by omega) (by omega) (by omega) hxpX 0).1
      (by rw [GridMaps.ofs_zero]; exact hlatJ)
    rwa [G.comp_σ_symm, GridMaps.ofs_zero] at this
  have hupJ : upN (hS (A)) (A).mT (A).k J (crd (A) J c) = xp := by
    rw [← hefxp]; exact upN_crd (A) J hJk xp hlatJ
  have hupJ' : upN (hS (A')) (A').mT (A').k J (crd (A') J ((A').ef (G.τ.map xp))) = G.τ.map xp :=
    upN_crd (A') J hJk' (G.τ.map xp) hlatJ'
  have htop : (admissibleFactorDataWith (A') .mean log oneC W' J).2 (crd (A') J ((A').ef (G.τ.map xp))) =
      (admissibleFactorDataWith (A) .mean log oneC W J).2 (crd (A) J c) := by
    have hA0 : AgreeOn W W' (upN (hS (A)) (A).mT (A).k J (crd (A) J c))
        (upN (hS (A')) (A').mT (A').k J (crd (A') J ((A').ef (G.τ.map xp)))) (fdRad h J 0) := by
      rw [hupJ, hupJ', hxpo]
      exact hagree _ _ fun i => by have := hwJR i; omega
    have h2 := (factorDataWith_agree₂ (A) (A') G.hL log W W' J hJk hJk' _ _ 0 hA0).2 0
      (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero, GridMaps.ofs_zero] at h2
  -- the chain of the parents
  have key : ∀ d j, j + d = J → ∀ (y : Site (nn (hS (A)) (A).mT (A).k j))
      (y' : Site (nn (hS (A')) (A').mT (A').k j)) (w : Fin 4 → ℤ),
      upN (hS (A)) (A).mT (A).k j y = ofs x w → (∀ i, |w i| ≤ (((2 * h + 1) ^ j : ℕ) : ℤ)) →
      upN (hS (A')) (A').mT (A').k j y' = G.τ.map (upN (hS (A)) (A).mT (A).k j y) →
      admissibleBlockRepresentativeWith (A') .mean log oneC W' p' j y' =
        admissibleBlockRepresentativeWith (A) .mean log oneC W ⟨(J, c), hJk, hΓ⟩ j y := by
    intro d
    induction d with
    | zero =>
      intro j hj y y' w _ _ _
      simp only [add_zero] at hj
      subst hj
      unfold admissibleBlockRepresentativeWith
      rw [Axial.rep_of_ge le_rfl, Axial.rep_of_ge le_rfl]
      exact congrArg Inv.inv htop
    | succ d ih =>
      intro j hj y y' w hyw hwb hyy'
      have hjJ : j < J := by omega
      have hjk : j < (A).k := by omega
      have hjk' : j < (A').k := by rw [hk]; exact hjk
      have hjm : j < m := by omega
      have hrecA : admissibleBlockRepresentativeWith (A) .mean log oneC W ⟨(J, c), hJk, hΓ⟩ j y =
          (transportFromParent (A) .mean oneC j y)⁻¹ *
            admissibleBlockRepresentativeWith (A) .mean log oneC W ⟨(J, c), hJk, hΓ⟩ (j + 1) (parent (A) j y) *
            transportFromParent (A) .mean W j y :=
        Axial.rep_of_lt (X := fun n => Site (nn (hS (A)) (A).mT (A).k n)) hjJ y
      have hrecA' : admissibleBlockRepresentativeWith (A') .mean log oneC W' p' j y' =
          (transportFromParent (A') .mean oneC j y')⁻¹ *
            admissibleBlockRepresentativeWith (A') .mean log oneC W' p' (j + 1) (parent (A') j y') *
            transportFromParent (A') .mean W' j y' :=
        Axial.rep_of_lt (X := fun n => Site (nn (hS (A')) (A').mT (A').k n)) hjJ y'
      rw [hrecA, hrecA']
      rw [transportFromParent_oneC, transportFromParent_oneC, _root_.inv_one, one_mul, one_mul]
      -- the parent of `y` and the offset of `y` in its block
      set q := parentCoordinate (A) j y with hqdef
      have hy := parentCoordinate_eq_ofs (A) hjk y
      set z := parent (A) j y with hzdef
      set o : Fin 4 → ℤ := fun σ => (((2 * h + 1) ^ j : ℕ) : ℤ) * offP h q σ with hodef
      have hupy : upN (hS (A)) (A).mT (A).k j y = ofs (upN (hS (A)) (A).mT (A).k (j + 1) z) o := by
        conv_lhs => rw [hy]
        rw [upN_ofs _ _ _ j hjk.le]
        rfl
      -- the fine site of the parent: at the offset `w − o` from `x`
      have hs : upN (hS (A)) (A).mT (A).k (j + 1) z = ofs x (w - o) := by
        have e := congrArg (fun a => ofs a (-o)) hupy
        simp only [ofs_ofs, add_neg_cancel, GridMaps.ofs_zero] at e
        rw [← e, hyw, sub_eq_add_neg]
        exact ofs_ofs x w (-o)
      have hob : ∀ i, |o i| ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) * (h : ℤ) := fun i => by
        have hq := abs_offP_le h q i
        have hP0 : (0 : ℤ) ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
        show |(((2 * h + 1) ^ j : ℕ) : ℤ) * offP h q i| ≤ _
        rw [abs_mul, abs_of_nonneg hP0]
        exact mul_le_mul_of_nonneg_left hq hP0
      have hpow : (((2 * h + 1) ^ (j + 1) : ℕ) : ℤ) =
          (((2 * h + 1) ^ j : ℕ) : ℤ) * (2 * (h : ℤ) + 1) := by push_cast; ring
      have hwo : ∀ i, |(w - o) i| ≤ (((2 * h + 1) ^ (j + 1) : ℕ) : ℤ) := fun i => by
        rw [Pi.sub_apply, hpow]
        have h1 := abs_sub (w i) (o i)
        have h2 := hwb i
        have h3 := hob i
        have hP0 : (0 : ℤ) ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
        have h4 : (((2 * h + 1) ^ j : ℕ) : ℤ) * (2 * (h : ℤ) + 1) =
            (((2 * h + 1) ^ j : ℕ) : ℤ) + 2 * ((((2 * h + 1) ^ j : ℕ) : ℤ) * (h : ℤ)) := by ring
        rw [h4]
        have h5 : (0 : ℤ) ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) * (h : ℤ) := mul_nonneg hP0 (Int.natCast_nonneg _)
        linarith only [h1, h2, h3, h5]
      have hch := hRchain' j hjm
      have hrad0 : (0 : ℤ) ≤ (radL h j (4 * h + 1) : ℤ) := Int.natCast_nonneg _
      have hwoR : ∀ i, |(w - o) i| ≤ (R : ℤ) := fun i => by have := hwo i; omega
      have hwR : ∀ i, |w i| ≤ (R : ℤ) := fun i => by
        have h1 := hwb i
        have hPj : (((2 * h + 1) ^ j : ℕ) : ℤ) ≤ (((2 * h + 1) ^ (j + 1) : ℕ) : ℤ) := by
          rw [hpow]
          have hP0 : (0 : ℤ) ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
          have h0 : (0 : ℤ) ≤ (((2 * h + 1) ^ j : ℕ) : ℤ) * (2 * (h : ℤ)) :=
            mul_nonneg hP0 (by positivity)
          linarith only [h0]
        omega
      -- the image of the fine site of the parent
      have hτs : G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z) =
          ofs (upN (hS (A')) (A').mT (A').k j y') (-o) := by
        rw [hyy', hyw, hs, hmapw _ hwoR, hmapw _ hwR, sub_eq_add_neg]
        exact (ofs_ofs (G.τ.map x) w (-o)).symm
      have hlat : InLat G.T.L (j + 1) (ofs x (w - o)) := by
        rw [← hs]; exact GridMaps.inLat_upN (A) (by omega) z
      have hlat' : InLat G.T'.L (j + 1) (G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z)) := by
        rw [hs, hmapw _ hwoR]
        have h := (G.inLat_ofs_iff (j := j + 1) (by omega) (by omega) (by rw [show G.T'.k = G.T.k from G.hk]; omega)
          hxX (w - o)).1 hlat
        rwa [G.comp_σ_symm] at h
      set z' := crd (A') (j + 1) ((A').ef (G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z))) with hz'def
      have hupz' : upN (hS (A')) (A').mT (A').k (j + 1) z' = G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z) :=
        upN_crd (A') (j + 1) (by omega) _ hlat'
      -- `y'` is the child of `z'` at the offset of `y`
      set q' : Pts (hS (A')) := cast (congrArg Pts hhh.symm) q with hq'def
      have hoff' : offP (hS (A')) q' = offP h q := offP_cast hhh.symm q
      have hy' : y' = ofs (up (hS (A')) (A').mT (A').k j z') (offP (hS (A')) q') := by
        refine PairTerms.upN_inj (S := A') hjk'.le ?_
        rw [upN_ofs _ _ _ j hjk'.le]
        show _ = ofs (upN (hS (A')) (A').mT (A').k (j + 1) z') _
        rw [hupz', hτs, ofs_ofs, hoff']
        have e : (fun σ => (((2 * hS (A') + 1) ^ j : ℕ) : ℤ) * offP h q σ) = o := by
          funext σ; rw [hhh]
        rw [e, neg_add_cancel, GridMaps.ofs_zero]
      have hpar' : parent (A') j y' = z' := by rw [hy']; exact parent_of_child (A') hjk' z' _ (offP_inM _ _)
      have hpc' : parentCoordinate (A') j y' = q' := by rw [hy']; exact parentCoordinate_child (A') hjk' z' q'
      rw [hpar']
      -- the parents correspond: the induction hypothesis
      have hrep := ih (j + 1) (by omega) z z' (w - o) hs hwo hupz'
      rw [hrep]
      refine congrArg (HMul.hMul _) ?_
      -- the transports from the parents agree
      show blockTransport .mean (averaged (A') W' j) (up (hS (A')) (A').mT (A').k j (parent (A') j y')) (hS (A'))
          (parentCoordinate (A') j y') =
        blockTransport .mean (averaged (A) W j) (up (hS (A)) (A).mT (A).k j z) (hS (A)) q
      rw [hpar', hpc']
      have hfine : AgreeOn W W' (upN (hS (A)) (A).mT (A).k j (up (hS (A)) (A).mT (A).k j z))
          (upN (hS (A')) (A').mT (A').k j (up (hS (A')) (A').mT (A').k j z')) (radL h j (4 * h + 1)) := by
        show AgreeOn W W' (upN (hS (A)) (A).mT (A).k (j + 1) z) (upN (hS (A')) (A').mT (A').k (j + 1) z') _
        rw [hupz', hs]
        exact hagree _ _ fun i => by have := hwo i; omega
      have hM := Mpow_agree₂ (hS (A)) (hS (A')) hhh (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) W W' j (by omega) (by omega)
        _ _ (4 * hS (A) + 1) hfine
      have ht := trans_agree₂ (hS (A)) (hS (A')) hhh hM le_rfl q'
      show trans (averaged (A') W' j) _ (hS (A')) q' = trans (averaged (A) W j) _ (hS (A)) q
      refine ht.trans ?_
      rw [hq'def, cast_cast, cast_eq]
      rfl
  -- at the level `0`
  have h0 := key J 0 (zero_add J) x (G.τ.map x) 0 (by rw [GridMaps.ofs_zero]; rfl)
    (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _) rfl
  unfold admissibleTransformationWith
  rw [hdet', hpdef]
  exact h0

/-- **The principal admissible transformation `w''` of corresponding cube charts is carried by the grid map**: the
transformation with the principal logarithm in the site factors (`principalAdmissibleTransformation`). -/
theorem principalAdmissibleTransformation_map [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1)
    (W : Config N (SequenceAverages.N0 (A))) (W' : Config N (SequenceAverages.N0 (A')))
    (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs x w ∈ G.X ∧ ∀ ν, W' ν (G.τ.map (ofs x w)) = W ν (ofs x w))
    (hRtop : ∀ j ≤ m, (((2 * hS G.T + 1) ^ j : ℕ) : ℤ) + (fdRad (hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRchain : ∀ j < m, (((2 * hS G.T + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS G.T) j (4 * hS G.T + 1) : ℤ) ≤ (R : ℤ))
    (hRN : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    principalAdmissibleTransformation (A') .mean oneC W' (G.τ.map x) =
      principalAdmissibleTransformation (A) .mean oneC W x :=
  G.admissibleTransformationWith_map hm hm' hmc hmc' Z Z' hm₁ _ hΩ hΩX hmM W W' x R hbox hRtop hRchain hRN hRN'

end WGrid
end GridMaps
end CoreLean
