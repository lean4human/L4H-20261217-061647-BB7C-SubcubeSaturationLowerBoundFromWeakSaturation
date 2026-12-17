import Target
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

-- An embedded cube has one fixed host direction for each of its directions.

def flipCubeBit {d : ℕ} (i : Fin d) (v : V600 d) : V600 d :=
  fun j => if j = i then !v j else v j

theorem flipCubeBit_ne {d : ℕ} (i : Fin d) (v : V600 d) : flipCubeBit i v ≠ v := by
  intro same
  have bit := congrFun same i
  cases hv : v i <;> simp [flipCubeBit, hv] at bit

theorem flipCubeBit_twice {d : ℕ} (i : Fin d) (v : V600 d) :
    flipCubeBit i (flipCubeBit i v) = v := by
  funext j
  by_cases hj : j = i <;> simp [flipCubeBit, hj]

theorem flipCubeBit_comm {d : ℕ} (i j : Fin d) (v : V600 d) :
    flipCubeBit i (flipCubeBit j v) = flipCubeBit j (flipCubeBit i v) := by
  funext k
  simp only [flipCubeBit]
  split_ifs <;> simp_all

theorem flipCubeBit_injective {d : ℕ} (v : V600 d) :
    Function.Injective (fun i : Fin d => flipCubeBit i v) := by
  intro i j same
  by_contra different
  have eq := congrFun same i
  cases hv : v i <;> simp [flipCubeBit, hv, different] at eq

theorem flipPair_in_cube {d : ℕ} (i : Fin d) (v : V600 d) :
    {v, flipCubeBit i v} ∈ cube600 d := by
  unfold cube600
  apply Finset.mem_biUnion.mpr
  refine ⟨v, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨flipCubeBit i v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
  have eq : (Finset.univ.filter fun j => v j ≠ flipCubeBit i v j) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      cases v i <;> simp [flipCubeBit]
    · simp [flipCubeBit, h]
  simp [eq]

theorem cubePair_flip {d : ℕ} {u v : V600 d} (edge : {u, v} ∈ cube600 d) :
    ∃ i : Fin d, flipCubeBit i u = v := by
  unfold cube600 at edge
  obtain ⟨a, _, edge⟩ := Finset.mem_biUnion.mp edge
  obtain ⟨b, hb, pair⟩ := Finset.mem_image.mp edge
  obtain ⟨i, single⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hb).2
  have different (j : Fin d) : a j ≠ b j ↔ j = i := by
    have member : j ∈ Finset.univ.filter (fun k => a k ≠ b k) ↔ j = i := by simp [single]
    simpa using member
  have flip : flipCubeBit i a = b := by
    funext j
    by_cases eq : j = i
    · subst j
      have ne := (different i).mpr rfl
      cases ha : a i <;> cases hb : b i <;> simp_all [flipCubeBit]
    · have same : a j = b j := by
        by_contra ne
        exact eq ((different j).mp ne)
      simpa [flipCubeBit, eq] using same
  have aIn : a ∈ ({u,v} : Finset (V600 d)) := by
    rw [← pair]
    simp
  have bIn : b ∈ ({u,v} : Finset (V600 d)) := by
    rw [← pair]
    simp
  have distinct : a ≠ b := by rw [← flip]; exact (flipCubeBit_ne i a).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at aIn bIn
  rcases aIn with rfl | rfl
  · have bv := bIn.resolve_left distinct.symm
    exact ⟨i, flip.trans bv⟩
  · have bu := bIn.resolve_right distinct.symm
    refine ⟨i, ?_⟩
    calc
      flipCubeBit i u = flipCubeBit i b := congrArg (flipCubeBit i) bu.symm
      _ = flipCubeBit i (flipCubeBit i a) := congrArg (flipCubeBit i) flip.symm
      _ = a := flipCubeBit_twice i a

theorem oppositeCubeDirections {d : ℕ} {u : V600 d} {i j k l : Fin d}
    (ij : i ≠ j) (jk : j ≠ k) (kl : k ≠ l) (li : l ≠ i)
    (closed : flipCubeBit l (flipCubeBit k (flipCubeBit j (flipCubeBit i u))) = u) :
    k = i ∧ l = j := by
  have ki : k = i := by
    by_contra different
    have atI := congrFun closed i
    have iNeL := li.symm
    have iNeK := Ne.symm different
    cases hv : u i <;> simp [flipCubeBit, iNeL, iNeK, ij, hv] at atI
  subst k
  refine ⟨rfl, ?_⟩
  by_contra different
  have atJ := congrFun closed j
  have jNeI := ij.symm
  have jNeL := Ne.symm different
  cases hv : u j <;> simp [flipCubeBit, jNeI, jNeL, hv] at atJ

theorem cubeEmbedding_edge {m d : ℕ} {f : V600 m → V600 d}
    (host : copy600 f ⊆ cube600 d) (i : Fin m) (v : V600 m) :
    ∃ j : Fin d, flipCubeBit j (f v) = f (flipCubeBit i v) := by
  apply cubePair_flip
  apply host
  apply Finset.mem_image.mpr
  refine ⟨{v, flipCubeBit i v}, flipPair_in_cube i v, ?_⟩
  simp

theorem flipCubeBit_two_ne {d : ℕ} {i j : Fin d} (different : i ≠ j) (v : V600 d) :
    flipCubeBit j (flipCubeBit i v) ≠ v := by
  intro eq
  apply different
  apply flipCubeBit_injective v
  have same := congrArg (flipCubeBit j) eq
  simpa only [flipCubeBit_twice] using same

theorem eq_of_map_flipInvariant {d : ℕ} {α : Type} (g : V600 d → α)
    (invariant : ∀ j v, g (flipCubeBit j v) = g v) (u v : V600 d) : g u = g v := by
  classical
  let different (x : V600 d) := Finset.univ.filter (fun j => x j ≠ v j)
  have main : ∀ n : ℕ, ∀ x : V600 d, (different x).card = n → g x = g v := by
    intro n
    induction n with
    | zero =>
        intro x cardZero
        have empty := Finset.card_eq_zero.mp cardZero
        have equal : x = v := by
          funext j
          by_contra unequal
          have member : j ∈ different x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, unequal⟩
          rw [empty] at member
          exact Finset.notMem_empty j member
        rw [equal]
    | succ n ih =>
        intro x size
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.zero_lt_succ n |>.trans_le size.ge)
        have differentAtJ := (Finset.mem_filter.mp hj).2
        have after : different (flipCubeBit j x) = (different x).erase j := by
          ext k
          by_cases eq : k = j
          · subst k
            cases hx : x j <;> cases hv : v j <;> simp_all [different, flipCubeBit]
          · change k ∈ Finset.univ.filter (fun t => flipCubeBit j x t ≠ v t) ↔
                k ∈ (Finset.univ.filter (fun t => x t ≠ v t)).erase j
            rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
            simp [flipCubeBit, eq]
        have smaller : (different (flipCubeBit j x)).card = n := by
          rw [after, Finset.card_erase_of_mem hj, size]
          simp
        exact (invariant j x).symm.trans (ih _ smaller)
  exact main _ u rfl

theorem cubeEmbedding_directions {m d : ℕ} {f : V600 m → V600 d}
    (injective : Function.Injective f) (host : copy600 f ⊆ cube600 d) :
    ∃ axis : Fin m → Fin d, Function.Injective axis ∧
      ∀ i v, flipCubeBit (axis i) (f v) = f (flipCubeBit i v) := by
  classical
  let direction (i : Fin m) (v : V600 m) := (cubeEmbedding_edge host i v).choose
  have step (i : Fin m) (v : V600 m) :
      flipCubeBit (direction i v) (f v) = f (flipCubeBit i v) :=
    (cubeEmbedding_edge host i v).choose_spec
  have sameAxis (i j : Fin m) (v : V600 m) :
      direction i (flipCubeBit j v) = direction i v := by
    by_cases ij : i = j
    · subst j
      apply flipCubeBit_injective (f (flipCubeBit i v))
      change flipCubeBit (direction i (flipCubeBit i v)) (f (flipCubeBit i v)) =
        flipCubeBit (direction i v) (f (flipCubeBit i v))
      calc
        _ = f v := by rw [step, flipCubeBit_twice]
        _ = _ := by
          conv_rhs => rw [← step i v]
          rw [flipCubeBit_twice]
    · let x := flipCubeBit i v
      let y := flipCubeBit j x
      let z := flipCubeBit j v
      let a := direction i v
      let b := direction j x
      let c := direction i z
      let e := direction j v
      have sa : flipCubeBit a (f v) = f x := step i v
      have sb : flipCubeBit b (f x) = f y := step j x
      have sz : flipCubeBit c (f z) = f y := by
        simpa only [z, y, x, flipCubeBit_comm i j v] using step i z
      have sv : flipCubeBit e (f v) = f z := step j v
      have sc : flipCubeBit c (f y) = f z := by rw [← sz, flipCubeBit_twice]
      have se : flipCubeBit e (f z) = f v := by rw [← sv, flipCubeBit_twice]
      have yNeV : y ≠ v := flipCubeBit_two_ne ij v
      have zNeX : z ≠ x := fun same => ij ((flipCubeBit_injective v same).symm)
      have ab : a ≠ b := by
        intro equal
        apply yNeV
        apply injective
        rw [← sb, ← sa, ← equal, flipCubeBit_twice]
      have bc : b ≠ c := by
        intro equal
        apply zNeX
        apply injective
        rw [← sc, ← sb, ← equal, flipCubeBit_twice]
      have ce : c ≠ e := by
        intro equal
        apply yNeV
        apply injective
        rw [← se, ← sc, ← equal, flipCubeBit_twice]
      have ea : e ≠ a := by
        intro equal
        apply zNeX
        apply injective
        rw [← sv, ← sa, equal]
      have closed : flipCubeBit e (flipCubeBit c (flipCubeBit b (flipCubeBit a (f v)))) =
          f v := by rw [sa, sb, sc, se]
      exact (oppositeCubeDirections ab bc ce ea closed).1
  let base : V600 m := fun _ => false
  refine ⟨fun i => direction i base, ?_, ?_⟩
  · intro i j same
    change direction i base = direction j base at same
    apply flipCubeBit_injective base
    apply injective
    rw [← step i base, ← step j base, same]
  · intro i v
    change flipCubeBit (direction i base) (f v) = f (flipCubeBit i v)
    rw [eq_of_map_flipInvariant (direction i) (sameAxis i) base v]
    exact step i v

-- Vandermonde vectors implement the general-position argument of Morrison, Noel and Scott.

def directionVector (r : ℕ) (x : ℚ) : Fin r → ℚ := fun j => x ^ j.val

theorem directionVectorsIndependent {r : ℕ} {I : Type} [Fintype I]
    (axis : I → ℚ) (distinct : Function.Injective axis) (small : Fintype.card I ≤ r) :
    LinearIndependent ℚ (directionVector r ∘ axis) := by
  classical
  let k := Fintype.card I
  let enumeration : I ≃ Fin k := Fintype.equivFin I
  let project : (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun v j => v (Fin.castLE small j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let matrix := Matrix.vandermonde (axis ∘ enumeration.symm)
  have independent : LinearIndependent ℚ matrix :=
    Matrix.linearIndependent_rows_of_det_ne_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr (distinct.comp enumeration.symm.injective))
  have projected : LinearIndependent ℚ (fun i : I => project (directionVector r (axis i))) := by
    have := independent.comp enumeration enumeration.injective
    have same : (matrix ∘ enumeration) = fun i : I => project (directionVector r (axis i)) := by
      funext i j
      change axis (enumeration.symm (enumeration i)) ^ j.val = axis i ^ j.val
      rw [enumeration.symm_apply_apply]
    rw [← same]
    exact this
  exact projected.of_comp project

theorem directionVectorRelation {m : ℕ} (positive : 1 ≤ m)
    (axis : Fin m → ℚ) (distinct : Function.Injective axis) :
    ∃ c : Fin m → ℚ, (∀ i, c i ≠ 0) ∧
      ∑ i, c i • directionVector (m - 1) (axis i) = 0 := by
  classical
  have dependent : ¬ LinearIndependent ℚ (directionVector (m - 1) ∘ axis) := by
    intro independent
    have cardinal := independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at cardinal
    omega
  obtain ⟨c, relation, anyNonzero⟩ := Fintype.not_linearIndependent_iff.mp dependent
  refine ⟨c, ?_, relation⟩
  intro j zero
  let other := (Finset.univ : Finset (Fin m)).erase j
  have cardOther : Fintype.card ↥other ≤ m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  have otherInd := directionVectorsIndependent (r := m - 1) (fun i : ↥other => axis i)
    (distinct.comp Subtype.val_injective) cardOther
  have otherSum : ∑ i : ↥other, c i • directionVector (m - 1) (axis i) = 0 := by
    rw [Finset.sum_coe_sort other (fun i => c i • directionVector (m - 1) (axis i))]
    have fullSum := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
      (fun i => c i • directionVector (m - 1) (axis i)) (Finset.mem_univ j)
    rw [zero, zero_smul, add_zero] at fullSum
    exact fullSum.trans relation
  have allOther := Fintype.linearIndependent_iff.mp otherInd (fun i : ↥other => c i) otherSum
  obtain ⟨i, nonzero⟩ := anyNonzero
  by_cases eq : i = j
  · exact nonzero (eq ▸ zero)
  · exact nonzero (allOther ⟨i, Finset.mem_erase.mpr ⟨eq, Finset.mem_univ i⟩⟩)

-- Each host edge carries its direction vector at both endpoints.

theorem cubeEdge_eq_flipPair {d : ℕ} {e : Finset (V600 d)} (edge : e ∈ cube600 d) :
    ∃ u : V600 d, ∃ i : Fin d, {u, flipCubeBit i u} = e := by
  have raw := edge
  unfold cube600 at raw
  obtain ⟨u, _, raw⟩ := Finset.mem_biUnion.mp raw
  obtain ⟨v, _, same⟩ := Finset.mem_image.mp raw
  obtain ⟨i, hi⟩ := cubePair_flip (same.symm ▸ edge)
  exact ⟨u, i, by rw [hi, same]⟩

theorem cubeEdge_eq_flipPair_of_mem {d : ℕ} {e : Finset (V600 d)} (edge : e ∈ cube600 d)
    {v : V600 d} (member : v ∈ e) : ∃ i : Fin d, {v, flipCubeBit i v} = e := by
  obtain ⟨u, i, rfl⟩ := cubeEdge_eq_flipPair edge
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact ⟨i, rfl⟩
  · exact ⟨i, by rw [flipCubeBit_twice, Finset.pair_comm]⟩

theorem flipPairs_injective {d : ℕ} (v : V600 d) :
    Function.Injective (fun i : Fin d => ({v, flipCubeBit i v} : Finset (V600 d))) := by
  intro i j same
  change ({v, flipCubeBit i v} : Finset (V600 d)) = {v, flipCubeBit j v} at same
  apply flipCubeBit_injective v
  have member : flipCubeBit i v ∈ ({v, flipCubeBit j v} : Finset (V600 d)) := by
    rw [← same]
    simp
  exact (Finset.mem_insert.mp member).resolve_left (flipCubeBit_ne i v) |> Finset.mem_singleton.mp

def edgeDirection {d : ℕ} (e : Finset (V600 d)) : Finset (Fin d) :=
  Finset.univ.filter (fun i => (e.image (fun u => u i)).card = 2)

theorem edgeDirection_flipPair {d : ℕ} (v : V600 d) (i : Fin d) :
    edgeDirection {v, flipCubeBit i v} = {i} := by
  ext j
  change j ∈ Finset.univ.filter (fun j => (({v, flipCubeBit i v} : Finset (V600 d)).image (· j)).card = 2) ↔ j ∈ ({i} : Finset (Fin d))
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, Finset.image_insert, Finset.image_singleton]
  by_cases ji : j = i
  · subst j
    cases h : v i <;> simp [flipCubeBit, h]
  · simp [ji, flipCubeBit]

def cubeAxisPoint {d : ℕ} (i : Fin d) : ℚ := i.val

theorem cubeAxisPoint_injective (d : ℕ) : Function.Injective (@cubeAxisPoint d) := by
  intro i j same
  change (i.val : ℚ) = (j.val : ℚ) at same
  exact Fin.ext (by exact_mod_cast same)

noncomputable def hostEdgeVector {d : ℕ} (r : ℕ) (e : Finset (V600 d)) (v : V600 d) :
    Fin r → ℚ :=
  if v ∈ e then ∑ i ∈ edgeDirection e, directionVector r (cubeAxisPoint i) else 0

theorem hostEdgeVector_flipPair {d : ℕ} (r : ℕ) (u : V600 d) (i : Fin d) (v : V600 d) :
    hostEdgeVector r {u, flipCubeBit i u} v =
      if v ∈ ({u, flipCubeBit i u} : Finset (V600 d))
      then directionVector r (cubeAxisPoint i) else 0 := by
  unfold hostEdgeVector
  rw [edgeDirection_flipPair, Finset.sum_singleton]

theorem imageEdgeMap_injective {m d : ℕ} {f : V600 m → V600 d}
    (injective : Function.Injective f) :
    Function.Injective (fun e : Finset (V600 m) => e.image f) := by
  intro e e' same
  change e.image f = e'.image f at same
  ext v
  constructor <;> intro member
  · have img : f v ∈ e'.image f := by rw [← same]; exact Finset.mem_image_of_mem f member
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp img
    rwa [injective hEq] at hu
  · have img : f v ∈ e.image f := by rw [same]; exact Finset.mem_image_of_mem f member
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp img
    rwa [injective hEq] at hu

-- Every forbidden copy supplies a dependence with all coefficients nonzero.

private theorem sumIncidentCopyEdges {m d : ℕ} {f : V600 m → V600 d}
    (injective : Function.Injective f)
    (axis : Fin m → Fin d)
    (axisSpec : ∀ i v, flipCubeBit (axis i) (f v) = f (flipCubeBit i v))
    (c : Fin m → ℚ) (v : V600 d) :
    (∑ e ∈ cube600 m, (∑ i ∈ edgeDirection e, c i) •
      hostEdgeVector (m - 1) (e.image f) v) =
        if v ∈ Set.range f then ∑ i, c i • directionVector (m - 1) (cubeAxisPoint (axis i))
        else 0 := by
  classical
  by_cases fromCopy : v ∈ Set.range f
  · obtain ⟨u, rfl⟩ := fromCopy
    rw [ite_eq_left ⟨u, rfl⟩]
    let incident := (cube600 m).filter (fun e => u ∈ e)
    let pair (i : Fin m) : Finset (V600 m) := {u, flipCubeBit i u}
    have restrict :
        (∑ e ∈ incident, (∑ i ∈ edgeDirection e, c i) •
          hostEdgeVector (m - 1) (e.image f) (f u)) =
        (∑ e ∈ cube600 m, (∑ i ∈ edgeDirection e, c i) •
          hostEdgeVector (m - 1) (e.image f) (f u)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e he excluded
      have absent : f u ∉ e.image f := by
        intro present
        obtain ⟨w, hw, same⟩ := Finset.mem_image.mp present
        exact excluded (Finset.mem_filter.mpr ⟨he, injective same ▸ hw⟩)
      simp [hostEdgeVector, absent]
    rw [← restrict]
    symm
    refine Finset.sum_bij (fun i _ => pair i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨flipPair_in_cube i u, by simp [pair]⟩
    · intro i _ j _ equal
      exact flipPairs_injective u equal
    · intro e he
      obtain ⟨i, eq⟩ := cubeEdge_eq_flipPair_of_mem (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2
      exact ⟨i, Finset.mem_univ i, eq⟩
    · intro i _
      simp only [pair, edgeDirection_flipPair, Finset.sum_singleton,
        Finset.image_insert, Finset.image_singleton]
      rw [← axisSpec i u, hostEdgeVector_flipPair, ite_eq_left (by simp)]
  · rw [ite_eq_right fromCopy]
    refine Finset.sum_eq_zero ?_
    intro e _
    have absent : v ∉ e.image f := fun h =>
      fromCopy (let ⟨u, _, same⟩ := Finset.mem_image.mp h; ⟨u, same⟩)
    simp [hostEdgeVector, absent]

theorem forbiddenCopyEdgeInSpan {m d : ℕ} (positive : 1 ≤ m)
    {C : G600 d} (forbidden : C ∈ subs600 d m) {e : Finset (V600 d)} (he : e ∈ C) :
    hostEdgeVector (m - 1) e ∈ Submodule.span ℚ
      (hostEdgeVector (m - 1) '' (↑(C.erase e) : Set (Finset (V600 d)))) := by
  classical
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp forbidden
  obtain ⟨injective, host⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨axis, axisInj, axisSpec⟩ := cubeEmbedding_directions injective host
  obtain ⟨c, nonzero, zero⟩ := directionVectorRelation positive
    (cubeAxisPoint ∘ axis) ((cubeAxisPoint_injective d).comp axisInj)
  simp only [Function.comp_apply] at zero
  have relation : ∑ b ∈ cube600 m, (∑ i ∈ edgeDirection b, c i) •
      hostEdgeVector (m - 1) (b.image f) = 0 := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    rw [sumIncidentCopyEdges injective axis axisSpec c v, zero, ite_self]
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
  let S := Submodule.span ℚ (hostEdgeVector (m - 1) ''
    (↑((copy600 f).erase (b.image f)) : Set (Finset (V600 d))))
  let coefficient (a : Finset (V600 m)) := ∑ i ∈ edgeDirection a, c i
  have coefficientNe : coefficient b ≠ 0 := by
    obtain ⟨u, i, rfl⟩ := cubeEdge_eq_flipPair hb
    simpa only [coefficient, edgeDirection_flipPair, Finset.sum_singleton] using nonzero i
  have remainingMem : ∑ a ∈ (cube600 m).erase b, coefficient a •
        hostEdgeVector (m - 1) (a.image f) ∈ S := by
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨a.image f, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · intro same
      exact (Finset.mem_erase.mp ha).1 (imageEdgeMap_injective injective same)
    · change a.image f ∈ (cube600 m).image (fun e => e.image f)
      exact Finset.mem_image_of_mem (fun e => e.image f) (Finset.mem_erase.mp ha).2
  have isolate : (∑ a ∈ (cube600 m).erase b, coefficient a • hostEdgeVector (m - 1) (a.image f)) +
      coefficient b • hostEdgeVector (m - 1) (b.image f) = 0 :=
    (Finset.sum_erase_add (cube600 m)
      (fun a => coefficient a • hostEdgeVector (m - 1) (a.image f)) hb).trans relation
  have scaled : coefficient b • hostEdgeVector (m - 1) (b.image f) ∈ S := by
    rw [eq_neg_of_add_eq_zero_right isolate]
    exact S.neg_mem remainingMem
  have result := S.smul_mem (coefficient b)⁻¹ scaled
  rwa [smul_smul, inv_mul_cancel₀ coefficientNe, one_smul] at result

-- Saturation ensures that the retained edge vectors span the host edge vectors.

theorem completionAfterAddingOtherEdges {α : Type} [DecidableEq α]
    {E F H : Finset α} {C : Finset (Finset α)}
    (saturated : sat600 E C F) (included : F ⊆ H)
    {e : α} (host : e ∈ E) (missing : e ∉ H) :
    ∃ c ∈ C, e ∈ c ∧ c.erase e ⊆ H := by
  obtain ⟨c, inFamily, contained⟩ := saturated.2.2 e host (fun h => missing (included h))
  have newEdge : e ∈ c := by
    by_contra absent
    apply saturated.2.1 c inFamily
    intro x hx
    exact (Finset.mem_insert.mp (contained hx)).resolve_left
      (fun eq => absent (eq ▸ hx))
  refine ⟨c, inFamily, newEdge, ?_⟩
  intro x hx
  obtain ⟨different, original⟩ := Finset.mem_erase.mp hx
  exact included ((Finset.mem_insert.mp (contained original)).resolve_left different)

theorem saturatedSpan {α K V : Type} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V]
    {E F : Finset α} {C : Finset (Finset α)} {f : α → V}
    (saturated : sat600 E C F)
    (dependent : ∀ c ∈ C, ∀ e ∈ c,
      f e ∈ Submodule.span K (f '' (↑(c.erase e) : Set α))) :
    Submodule.span K (f '' (↑F : Set α)) =
      Submodule.span K (f '' (↑E : Set α)) := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono saturated.1)
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, host, rfl⟩
    by_cases he : e ∈ F
    · exact Submodule.subset_span ⟨e, he, rfl⟩
    · obtain ⟨c, hc, edge, contains⟩ :=
        completionAfterAddingOtherEdges saturated (Finset.Subset.refl F) host he
      exact Submodule.span_mono (Set.image_mono contains) (dependent c hc e edge)

theorem saturatedCardAtLeastIndependent {α K V ι : Type} [DecidableEq α]
    [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {E F : Finset α} {C : Finset (Finset α)} {f : α → V}
    (saturated : sat600 E C F)
    (dependent : ∀ c ∈ C, ∀ e ∈ c,
      f e ∈ Submodule.span K (f '' (↑(c.erase e) : Set α)))
    {g : ι → V} (independent : LinearIndependent K g)
    (inHostSpan : ∀ i, g i ∈ Submodule.span K (f '' (↑E : Set α))) :
    Fintype.card ι ≤ F.card := by
  classical
  have imageFinite : (f '' (↑F : Set α)).Finite := F.finite_toSet.image f
  let := imageFinite.fintype
  have := FiniteDimensional.span_of_finite (K := K) imageFinite
  have covered : ∀ i, g i ∈ Submodule.span K (f '' (↑F : Set α)) := by
    intro i
    rw [saturatedSpan saturated dependent]
    exact inHostSpan i
  have rankLower := (independent.codRestrict _ covered).fintype_card_le_finrank
  have rankUpper := finrank_span_le_card (R := K) (f '' (↑F : Set α))
  have cardinal : (f '' (↑F : Set α)).toFinset = F.image f := by
    ext x
    simp
  rw [cardinal] at rankUpper
  exact rankLower.trans (rankUpper.trans Finset.card_image_le)

-- A relation at a vertex of maximum weight only sees its own backward edges.

theorem linearIndependentOfMaximalBlock
    {K V W I B : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (g : I → V) (owner : I → B) (weight : B → ℕ) (project : B → V →ₗ[K] W)
    (withinBlock : ∀ b, LinearIndepOn K (fun i => project b (g i)) {i | owner i = b})
    (otherBlock : ∀ i b, owner i ≠ b → weight (owner i) ≤ weight b → project b (g i) = 0) :
    LinearIndependent K g := by
  classical
  rw [linearIndependent_iff']
  intro indices coefficients relation i hi
  by_contra nonzero
  let active := indices.filter (fun j => coefficients j ≠ 0)
  have activeNonempty : active.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, nonzero⟩⟩
  obtain ⟨topIndex, topActive, topWeight⟩ :=
    active.exists_max_image (fun j => weight (owner j)) activeNonempty
  let topBlock := owner topIndex
  let block := indices.filter (fun j => owner j = topBlock)
  have topInBlock : topIndex ∈ block :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp topActive).1, rfl⟩
  have projectionZero : ∑ j ∈ indices, coefficients j • project topBlock (g j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (project topBlock) relation
  have restrict : ∑ j ∈ block, coefficients j • project topBlock (g j) =
      ∑ j ∈ indices, coefficients j • project topBlock (g j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj excluded
    by_cases zero : coefficients j = 0
    · rw [zero, zero_smul]
    · have different : owner j ≠ topBlock := fun equal => excluded (Finset.mem_filter.mpr ⟨hj, equal⟩)
      have leTop := topWeight j (Finset.mem_filter.mpr ⟨hj, zero⟩)
      rw [otherBlock j topBlock different leTop, smul_zero]
  have blockSubset : (block : Set I) ⊆ {j | owner j = topBlock} := fun _ hj =>
    (Finset.mem_filter.mp hj).2
  have impossible :=
    linearIndepOn_iff'.mp (withinBlock topBlock) block coefficients blockSubset
      (restrict.trans projectionZero) topIndex topInBlock
  exact (Finset.mem_filter.mp topActive).2 impossible

-- Select up to m minus one backward edges from each vertex.

def cubeSupport {d : ℕ} (v : V600 d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => v i = true)

def cubeWeight {d : ℕ} (v : V600 d) : ℕ := (cubeSupport v).card

private theorem cubeWeight_flip_lt {d : ℕ} {v : V600 d} {i : Fin d}
    (member : i ∈ cubeSupport v) : cubeWeight (flipCubeBit i v) < cubeWeight v := by
  have one := (Finset.mem_filter.mp member).2
  have erase : cubeSupport (flipCubeBit i v) = (cubeSupport v).erase i := by
    ext j
    change j ∈ Finset.univ.filter (fun t => flipCubeBit i v t = true) ↔
      j ∈ (Finset.univ.filter (fun t => v t = true)).erase i
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases eq : j = i
    · subst j
      simp [flipCubeBit, one]
    · simp [flipCubeBit, eq]
  exact show (cubeSupport (flipCubeBit i v)).card < (cubeSupport v).card by
    rw [erase]
    exact Finset.card_erase_lt_of_mem member

abbrev BackwardEdgeIndex (d r : ℕ) := Σ v : V600 d, Fin (min r (cubeWeight v))

private def backwardAxis {d r : ℕ} (e : BackwardEdgeIndex d r) : Fin d :=
  (cubeSupport e.1).orderEmbOfFin rfl (Fin.castLE (min_le_right _ _) e.2)

private theorem backwardAxis_mem {d r : ℕ} (e : BackwardEdgeIndex d r) :
    backwardAxis e ∈ cubeSupport e.1 :=
  Finset.orderEmbOfFin_mem _ _ _

private theorem backwardAxis_injective_sameVertex {d r : ℕ} {e f : BackwardEdgeIndex d r}
    (sameVertex : e.1 = f.1) (sameAxis : backwardAxis e = backwardAxis f) : e = f := by
  rcases e with ⟨v, i⟩
  rcases f with ⟨w, j⟩
  dsimp at sameVertex
  subst w
  have samePosition := (Finset.orderEmbOfFin (cubeSupport v) rfl).injective sameAxis
  have valEquality : i.val = j.val := congrArg (fun k : Fin (cubeWeight v) => k.val) samePosition
  have eq : i = j := Fin.ext valEquality
  cases eq
  rfl

private def backwardEdge {d r : ℕ} (e : BackwardEdgeIndex d r) : Finset (V600 d) :=
  {e.1, flipCubeBit (backwardAxis e) e.1}

private def vertexProjection (d r : ℕ) (u : V600 d) :
    (V600 d → (Fin r → ℚ)) →ₗ[ℚ] (Fin r → ℚ) where
  toFun f := f u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem backwardVectorsIndependent (d r : ℕ) :
    LinearIndependent ℚ (fun e : BackwardEdgeIndex d r => hostEdgeVector r (backwardEdge e)) := by
  classical
  apply linearIndependentOfMaximalBlock _ Sigma.fst cubeWeight (vertexProjection d r)
  · intro v
    let I := {e : BackwardEdgeIndex d r // e.1 = v}
    let : Fintype I := Fintype.ofFinite I
    let index : I → Fin r := fun e => Fin.castLE (min_le_left _ _) e.val.2
    have indexInj : Function.Injective index := by
      rintro ⟨⟨u, i⟩, hu⟩ ⟨⟨w, j⟩, hw⟩ sameIndex
      have eq : u = w := hu.trans hw.symm
      subst w
      have valEquality : i.val = j.val := congrArg (fun k : Fin r => k.val) sameIndex
      have ij : i = j := Fin.ext valEquality
      cases ij
      rfl
    have cardI : Fintype.card I ≤ r := by
      simpa using Fintype.card_le_of_injective index indexInj
    let axes : I → ℚ := fun e => cubeAxisPoint (backwardAxis e.val)
    have axesInj : Function.Injective axes := by
      intro e f equal
      exact Subtype.ext (backwardAxis_injective_sameVertex (e.property.trans f.property.symm)
        (cubeAxisPoint_injective d equal))
    have independent := directionVectorsIndependent axes axesInj cardI
    change LinearIndependent ℚ (fun e : I => vertexProjection d r v (hostEdgeVector r (backwardEdge e.val)))
    have equate : (fun e : I => vertexProjection d r v (hostEdgeVector r (backwardEdge e.val))) =
        directionVector r ∘ axes := by
      funext e
      change hostEdgeVector r {e.val.1, flipCubeBit (backwardAxis e.val) e.val.1} v =
        directionVector r (cubeAxisPoint (backwardAxis e.val))
      rw [hostEdgeVector_flipPair, ite_eq_left (by simp [e.property])]
    rw [equate]
    exact independent
  · intro e v different leWeight
    change hostEdgeVector r {e.1, flipCubeBit (backwardAxis e) e.1} v = 0
    rw [hostEdgeVector_flipPair]
    apply ite_eq_right
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨different.symm, ?_⟩
    intro same
    rw [same] at leWeight
    exact (not_le_of_gt (cubeWeight_flip_lt (backwardAxis_mem e))) leWeight

theorem saturated_card_ge_backward (m d : ℕ) (positive : 1 ≤ m) {F : G600 d}
    (saturated : sat600 (cube600 d) (subs600 d m) F) :
    Fintype.card (BackwardEdgeIndex d (m - 1)) ≤ F.card := by
  apply saturatedCardAtLeastIndependent saturated
    (fun C hC e he => forbiddenCopyEdgeInSpan positive hC he)
    (backwardVectorsIndependent d (m - 1))
  intro e
  apply Submodule.subset_span
  exact ⟨backwardEdge e, flipPair_in_cube (backwardAxis e) e.1, rfl⟩

-- Count the selected edges by the number of one bits at each vertex.

private def weightLayerEquiv (d j : ℕ) :
    ↥((Finset.univ : Finset (V600 d)).filter (fun v => cubeWeight v = j)) ≃
      ↥((Finset.univ : Finset (Fin d)).powersetCard j) where
  toFun v := ⟨cubeSupport v.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.mem_filter.mp v.property).2⟩⟩
  invFun s := ⟨fun i => decide (i ∈ s.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have equal : cubeSupport (fun i => decide (i ∈ s.val)) = s.val := by
      ext i
      simp [cubeSupport]
    change (cubeSupport (fun i => decide (i ∈ s.val))).card = j
    rw [equal]
    exact (Finset.mem_powersetCard.mp s.property).2⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    change decide (i ∈ cubeSupport v.val) = v.val i
    cases h : v.val i <;> simp [cubeSupport, h]
  right_inv s := by
    apply Subtype.ext
    change cubeSupport (fun i => decide (i ∈ s.val)) = s.val
    ext i
    simp [cubeSupport]

theorem cubeWeightLayerCard (d j : ℕ) :
    ((Finset.univ : Finset (V600 d)).filter (fun v => cubeWeight v = j)).card = d.choose j := by
  have card := Fintype.card_congr (weightLayerEquiv d j)
  simpa only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    using card

private theorem countDeficit (r w : ℕ) :
    r - w = ∑ j ∈ Finset.range r, if w = j then r - j else 0 := by
  classical
  by_cases h : w < r
  · symm
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_range.mpr h)]
    · simp
    · intro j _ ne
      simp [ne.symm]
  · have zero : r - w = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have ne : w ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [ne]

theorem backwardIndex_count (d r : ℕ) :
    Fintype.card (BackwardEdgeIndex d r) + ∑ j ∈ Finset.range r, (r - j) * d.choose j =
      r * 2^d := by
  classical
  have count : Fintype.card (BackwardEdgeIndex d r) = ∑ v : V600 d, min r (cubeWeight v) := by
    simp [BackwardEdgeIndex, Fintype.card_sigma]
  have deficit : (∑ v : V600 d, (r - cubeWeight v)) =
      ∑ j ∈ Finset.range r, (r - j) * d.choose j := by
    have replace : (∑ v : V600 d, (r - cubeWeight v)) =
        ∑ v : V600 d, ∑ j ∈ Finset.range r, if cubeWeight v = j then r - j else 0 :=
      Finset.sum_congr rfl (fun v _ => countDeficit r (cubeWeight v))
    rw [replace, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, cubeWeightLayerCard, Nat.mul_comm]
    rfl
  rw [count, ← deficit, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : V600 d, r := by
      apply Finset.sum_congr rfl
      intro v _
      rcases le_total r (cubeWeight v) with le | le
      · simp [min_eq_left le, Nat.sub_eq_zero_of_le le]
      · rw [min_eq_right le]
        omega
    _ = _ := by
      simp [Finset.sum_const, Nat.mul_comm]

-- For fixed m the binomial correction is negligible compared with the cube order.

open Filter
open scoped BigOperators Topology

private theorem chooseErrorEventuallySmall (m : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (∑ j ∈ Finset.range (m - 1), ((m : ℝ) - 1 - j) * (d.choose j : ℝ)) ≤
        ε * (2 : ℝ)^d := by
  have limit : Tendsto
      (fun d : ℕ => ∑ j ∈ Finset.range (m - 1), (m : ℝ) * ((d : ℝ)^j / (2 : ℝ)^d))
      atTop (𝓝 0) := by
    have each (j : ℕ) :
        Tendsto (fun d : ℕ => (m : ℝ) * ((d : ℝ)^j / (2 : ℝ)^d)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1 : ℝ) < 2)).const_mul
          (m : ℝ)
    simpa using tendsto_finsetSum (Finset.range (m - 1)) (fun i _ => each i)
  filter_upwards [(tendsto_order.1 limit).2 ε positive] with d small
  have positivePower : (0 : ℝ) < 2^d := by positivity
  apply (div_le_iff₀ positivePower).mp
  rw [Finset.sum_div]
  refine le_trans (Finset.sum_le_sum ?_) small.le
  intro j _
  simp only [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right positivePower).2
  have castChoose : (d.choose j : ℝ) ≤ (d : ℝ)^j := by
    exact_mod_cast Nat.choose_le_pow d j
  have nonnegChoose : 0 ≤ (d.choose j : ℝ) := by positivity
  have nonnegDim : 0 ≤ (m : ℝ) := by positivity
  calc
    ((m : ℝ) - 1 - j) * (d.choose j : ℝ) ≤ (m : ℝ) * (d.choose j : ℝ) := by
      gcongr
      have : 0 ≤ (j : ℝ) := by positivity
      linarith
    _ ≤ (m : ℝ) * (d : ℝ)^j := mul_le_mul_of_nonneg_left castChoose nonnegDim

theorem weakSaturationFormulaSuffices
    (finiteLowerBound : ∀ m d : ℕ, 2 ≤ m → m ≤ d → ∀ F,
      sat600 (cube600 d) (subs600 d m) F →
      ((m : ℝ) - 1) * 2^d -
        (∑ j ∈ Finset.range (m - 1), ((m : ℝ) - 1 - j) * (d.choose j : ℝ)) ≤
          (F.card : ℝ)) :
    wishpool_target_prop := by
  intro m hm ε hε
  obtain ⟨D, bound⟩ := eventually_atTop.1 (chooseErrorEventuallySmall m hε)
  refine ⟨max m D, ?_⟩
  intro d hd F hF
  have small := bound d ((le_max_right m D).trans hd)
  have finite := finiteLowerBound m d hm ((le_max_left m D).trans hd) F hF
  rw [sub_mul]
  linarith

-- Apply the finite rank bound and the limiting estimate to the admitted target.

theorem wishpool_solution : wishpool_target_prop := by
  apply weakSaturationFormulaSuffices
  intro m d hm _ F saturated
  have lower := saturated_card_ge_backward m d (by omega) saturated
  have hCast : (Fintype.card (BackwardEdgeIndex d (m - 1)) : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast lower
  have equation := backwardIndex_count d (m - 1)
  have realEquation := congrArg (fun n : ℕ => (n : ℝ)) equation
  push_cast at realEquation
  have castM : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have castTerm (j : ℕ) (hj : j ∈ Finset.range (m - 1)) :
      ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
    rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj)), castM]
  have sumEq : (∑ j ∈ Finset.range (m - 1), ((m - 1 - j : ℕ) : ℝ) * (d.choose j : ℝ)) =
      ∑ j ∈ Finset.range (m - 1), ((m : ℝ) - 1 - j) * (d.choose j : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [castTerm j hj]
  rw [castM, sumEq] at realEquation
  linarith
