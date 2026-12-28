# Nachtrag 3 zum Ω-Vorspann (Claude, 28.12.2026)

Anlass ist ein zweiter Einwand von Antaris. Frühere Fassungen bleiben unverändert, bei Abweichungen gilt dieser Text.

**Einwand, sinngemäß:** Ω ist konstruktiv gegeben, nicht als primitives Objekt. Der Rahmen ist die Typentheorie. Der Baum wächst nicht, er wird aber aufgebaut, und gerade aus diesem Aufbau lassen sich Vorzeichen beweisen. Ein bloß gesetzter Graph kann sie nicht unterscheiden. Dasselbe gilt für die Doppelrolle jedes Knotens als Kind und Elternknoten, bis hin zur Doppelüberlagerung.

**Ergebnis:** Der Einwand trifft zwei meiner Textvorschläge. Den Zusammenhang mit Vorzeichen und Doppelrolle belegt der Bestand, die Doppelüberlagerung in einem genau begrenzten Umfang.

## A. Was sich im Text ändert

1. **Nachtrag 2, B:** „Gegeben ist immer ganz Ω“ wird ersetzt. Der Satz ließ offen, woher Ω kommt.
2. **Erstgutachten, Satz 1:** Der Zusatz „als unbeschrifteter gerichteter Baum bis auf Isomorphie bestimmt“ kommt aus dem Satz heraus. Er ist richtig, beschreibt aber nur den fertigen Graphen und lässt genau die Daten weg, aus denen später Vorzeichen folgen. Er taugt höchstens als Kontrast.

**Vorschlag für den Vorspann:**
> Wir setzen Ω nicht als Graphen voraus. In der Typentheorie bilden wir Listen und Wörter, daraus die Zahlen und daraus Ω mit Vorgänger, Kindern und deren Zählung. Das ist kein zeitliches Wachstum, sondern eine Folge von Definitionen. Konstruiert ist dabei ganz Ω, und jede Reduktion bezieht sich auf dieses eine Objekt. Den Aufbau legen wir offen, weil er Unterschiede festhält, die der fertige Graph nicht mehr zeigt. Dazu gehören Vorzeichen.

**Genauigkeit zum Rahmen:** Listen und Wörter sind induktive Typen, also in der Typentheorie gebildet. Die Quotientenbildung selbst (`Quot`, `Quot.sound`) gehört in Lean zum Rahmen. Konstruiert sind die einzelnen Quotienten wie ℚ und ℝ. ℤ kommt ohne `Quot` aus, als normalisiertes Paar.

## B. Vorzeichen: Der Endzustand reicht nicht

| Aussage | Beleg |
|---|---|
| Wählt man erst Kind i, dann j, hat J_ij den Orientierungswert +1, umgekehrt −1. Beide erfüllen J² = −1 auf der Ebene von e_i und e_j. | `histJ_orient`, `histJ_orient_rev`, `histJ_sq_ij`, `histJ_sq_ji` |
| Zwei vollständige Reihenfolgen am Viererstern enden im selben Netz und haben entgegengesetzte Orientierung. | `ZornInfo.finalNet_same`, `ZornInfo.histVol_differ` |
| Nach Elimination des Zentrums ist der Kommutator null, die Information ist weg. | `omegaMarkedHistory_orientation_and_schurLoss` (G141) |

**Damit ist bewiesen: Das Vorzeichen ist keine Funktion des fertigen Netzes.**

*Grenze:* Vertauscht man die Namen i und j, geht J_ij in J_ji über (`histJ_conj`). Das Vorzeichen folgt also aus der Reihenfolge, nicht aus zwei namenlosen Kindern. In der Konstruktion ist eine Reihenfolge vorhanden, weil die Kinder durch ℕ gezählt sind und 1 vor 2 aufgebaut wird. Ein gesetzter Graph mit derselben Zählung könnte dasselbe leisten. Dort wäre sie aber eine zusätzliche Annahme, hier ist sie Teil des Aufbaus.

## C. Doppelrolle und Doppelüberlagerung

**Doppelrolle:** Die Kante (v, c) ist zugleich Kindkante im Stern von v und Elternkante im Stern des Kindes (`omegaChildStar_parentEdge`, G102). Beide Sterne haben je einen Projektor auf demselben Raum. Er heiße P für den Elternstern und Q für den Kindstern.

**Was daraus auf der markierten Ebene folgt** (G598, G599, G603; zwei markierte Kinder am Elternstern, drei am Kindstern):
- J = 2(PQ − QP) erfüllt J² = −1 und J⁴ = 1. Vertauscht man P und Q, wechselt J nach dieser Definition das Vorzeichen. Eltern und Kind sind in Ω durch die Richtung unterschieden.
- J kehrt durch Konjugation die Vektoren der Ebene um. Zweimal angewandt kommt jeder Vektor zurück (`r166ShellVector_double_conjugation`), der Zustand aber mit Faktor −1 (`r165ShellPlane_complex_square`, `r166ShellSpin_square_not_fixed`). Erst nach viermal J ist auch der Zustand wieder derselbe (`r165ShellPlane_complex_four`).

Das ist das Kennzeichen der Doppelüberlagerung, und es entsteht hier aus den beiden konkurrierenden Antworten derselben Kante.

**Was damit noch nicht bewiesen ist:**
- Der Beweis gilt für diese markierte Ebene und diese Sterngrößen, bei denen der Winkel passt. Er gilt nicht für beliebige Kinderzahlen.
- Die endliche Fassung Q8 → V4 ohne multiplikativen Schnitt steht nativ (`ResponseSpinFixture`). Ihr Lift ist dort eigens definiert, also nicht aus der Doppelrolle hergeleitet.
- Die volle stetige Überlagerung SL(2,ℂ) → SO⁺(1,3) steht auf der Vergleichsseite mit Mathlib. Eine markierte Brücke gibt es (CL-40), eine vollständige Herleitung aus den Responses nicht.

*Formulierung für den Text:* „Schon auf einer markierten Ebene erzeugen die beiden Rollen einer Kante das Vorzeichenverhalten einer Doppelüberlagerung.“ Nicht: „Die Doppelüberlagerung der Lorentzgruppe folgt aus Ω.“

## D. Roter Faden für alle Paper

Die Frage „Was sieht man nur, wenn man den Aufbau kennt?“ verbindet diese Beispiele. Ich schlage sie als Leitfrage des gemeinsamen Vorspanns vor, mit einem einzigen Beispiel: gleiches Endnetz, entgegengesetztes Vorzeichen. Das ist kurz und vollständig bewiesen. Die Doppelüberlagerung gehört mit den genannten Grenzen in das jeweilige Paper.

## Prüfung und Rolle

`Construction.lean` gibt 11 Aussagen und 14 Axiomprofile aus: nur `propext` und `Quot.sound`, die drei Q8-Sätze ohne Axiom (Lean 4.35.0, native Quellen gleich `8114cd16`, `construction.log`). Es sind Bestandssätze, keine neuen Beweise. Die Textvorschläge stammen von mir, prüfen muss sie Dot.
