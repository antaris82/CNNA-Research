# O6 als Temperatursensor: Kandidatenentwurf
Basis: fcfa0ab7754f898dc3fe22afba1829be82636fbe, Lean 4.35.0. Kein Katalogevent, kein Status candidate_ready. ArmVacuumDraft.lean ist eine unveränderte lokale Abhängigkeit aus dem O6-Vakuumpaket.
    
## Vorhandener Bestand
- CL-88/P06: Im ausgewählten gleichgewichteten Haar-Zylinderträger (nicht im vollen nativen Ω-Kantenraum) ist die Gibbs-Partition für den logarithmischen Wortgenerator formalisiert: Z(β)=(q−1)/(1−q^(1−β)) für β>1. Positive Wurzelfaser-Masse bei β>1, kritische Wortmomente bei β=1, keine Gibbs-Spur an der kritischen Stelle. Identifikation des Grenzwertes als abstrakter Cuntz-KMS-Zustand über den externen Vergleichssatz; keine physikalische Temperatur.
- CL-25: Momentenrestriktion liefert P-Gewicht ≤(m−1)/(m+1); separates No-Go für gemeinsame Höhendynamik von Translation und zwei Kindisometrien.
- CL-30: Verschiedene kanonische Aritätsgewichte widersprechen sich am identischen Projektor. CL-23a: kein normaler Zustand invariant unter allen primitiven Ω-Reflexionen. Das schließt kein beliebiges Gleichgewicht für eine enger bestimmte Dynamik aus.
- CL-50/CL-104: Regionale autonome Dämpfung in bezeichneten Fällen, kein Temperaturgesetz. CL-107: erhaltende Modenrotationen, keine Wahl einer thermischen Belegung.

## Kernelgeprüfter Kern
Der wirkliche CL-104-Schritt auf x u+y v₀ liest a x−v y im Speicher, wobei a=cl104A, v=cl104Beta. Die beiden Kohärenzzeichen geben denselben Eingangsbestand an Gewichten, aber eine Speicherausgangsdifferenz 4 a v x y. Keine populationsautonome Dynamik aus dem Paar der Eingangsgewichte allein, wenn der Mischterm nicht verschwindet. Die exakt symmetrische Zeichenmittelung ergibt a² x²+v² y². Eine physikalische Mischung oder ein Zurücksetzen des Eingangs wird dadurch weder erzeugt noch vorausgesetzt.
    
Falls ein autonomer Zufluss (oder ein bewiesener Grenzübergang) denselben affinen Update mit stabiler Zuflussbelegung h tatsächlich realisiert, ist der einzige Fixpunkt h und der Kontrastfaktor a². Derselbe Auslassparameter a passt also zu allen h und bestimmt allein keine Temperatur. Die generische Nachbarbilanz mit nichtverschwindendem Abwärtsgewicht und gemeinsamem Auf/Ab-Verhältnis q erzwingt p_j=q^j p₀. Der Test ist an die schon kernelgeprüfte O6-Lücke Δ=2r im festen Armgrenzwert gebunden, nicht an die wechselnden Lücken im endlichen Taper-Fenster.

## Interpretation außerhalb Lean
Erst eine ausdrücklich bestimmte gemeinsame Zeitentwicklung und ein aus konkreten Ω-Kopplungen gewonnener Rücklauf können einen Thermometertest liefern. Miss das Verhältnis q(Δ)=Γ↑(Δ)/Γ↓(Δ) für mindestens zwei Lücken auf demselben Träger, teste es zusätzlich gegen unterschiedliche Phasen und Präparationen. Für eine gemeinsame inverse Temperatur muss −log q(Δ)/Δ für die verschiedenen Lücken übereinstimmen, z.B. q(2Δ)=q(Δ)². Bloße Stationarität, symmetrische Zeichenmittelung, eine Dämpfungsrate oder ein einziger gefitteter Übergang genügen nicht. Das ist zunächst ein reduzierter detaillierter-Bilanztest, kein vollständiger KMS-Beweis. Ohne eine aus derselben Dynamik begründete Energie- und Zeitskala wird keine Temperatur in Kelvin abgeleitet.
    
Konkreter nächster Schritt: tatsächliche Ω-Zuflussrückführung plus O6-Sonde mit zwei Lücken. Aus demselben unveränderten autonomen Schritt beide Raten und die Unterdrückung des Mischterms nachweisen (oder gezielt widerlegen); keine Frischbath-, Resampling- oder Reset-Regel hinzufügen. Der einseitige CL-104-Kanal allein kann das gerade nicht liefern.
    
Vergleich: Fewster, Juárez-Aubry, Louko, Waiting for Unruh, arXiv:1605.01316, §4 (KMS vs. detaillierte Bilanz unter dort angegebenen Voraussetzungen und Grenzen endlicher Messdauer).

## Begleitentwurf: offenes Vakuum
O6OpenVacuumDraft.lean bindet den vorher geprüften offenen Auslass an dieselbe Haar-Mode: Der CL-104-Speicher ist definitionsgleich mit der ersten O6-Auslaufmode eines anders markierten Standorts am selben Ω-Knoten. Die Mode ist ein endlicher O6-Grundvektor, verlässt aber unter dem geöffneten CL-104-Schritt ihren Strahl. Die lokale Überlebensenergie ist exakt die Quadratpotenz des Speicherfaktors. Das ist kohärenter Export, kein Coleman-Tunneln und kein Thermalzustand.

## Replay
Im sauberen Repository auf der angegebenen Revision mit gepinntem Lean zunächst die vorhandenen Module bauen:
```sh
lake build +Phase3_0204.FoilO6EnergyTransportBoundary +Phase3_0212.CL104Outlet +TreeAnalysis.ApproxClosure +Rootless_Global.G495HaarGlobalDirichlet +Rootless_Global.G0j46RealZeroEnergyRigidity
lake env bash /path/to/check.sh
python3 /path/to/exact_controls.py
```
Audit.lean.txt ist nur das externe Prüfprogramm, keine Produktionsabhängigkeit. Die exakten Kontrollen sind keine Zeit-, Mess- oder Temperaturmodelle.
