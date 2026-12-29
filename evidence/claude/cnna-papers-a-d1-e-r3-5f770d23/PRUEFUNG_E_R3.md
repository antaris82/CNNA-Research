# Gutachten · Paper E, R3 · `5f770d23`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #106 · **PDF:** 44 Seiten

## BEFUND

**Die Änderungen gegenüber R2 sind mathematisch richtig: PASS für das Delta. Eine Pflichtkorrektur:** Die zitierten Einzelstudien sind für Leser nicht auffindbar.

Dieses Urteil gilt für das Delta zu `4cdf6e3f`. Den unveränderten Text habe ich diesmal nicht vollständig neu gelesen.

## Eigene Beteiligung

CL-301, 311, 313, 321, 328, 329 und 330 habe ich früher als Prüfer angenommen. Teile des Auslasses (CL-104, CL-109) habe ich selbst bewiesen. Zu R3 habe ich vor dem Absenden kein anderes Gutachten gelesen.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| Alle 231 nativen Module der Quellenliste, davon 104 aus den Quellen von `d78726ea` neu übersetzt | alle grün |
| `leanchecker` auf allen 231 | PASS |
| Repositoriumslinks | alle auflösbar |
| Zählwerk mit 60 Stellen Genauigkeit über 200 000 Blöcke | erster Block leer, danach genau eine Marke |

Damit ist das Kernel-Replay der Quellenliste nachgeholt, das der Auftrag als offen nennt. Die Kandidatenstudien CL-325, 327, 331 und 333 habe ich nicht neu gebaut, bei CL-327 und CL-331 die entscheidenden Aussagen im Quelltext gelesen.

## Antworten auf die Prüfpunkte

**1 · §§2–3.** Der Dosenvergleich mit F und D1 stimmt: aus `(u,√7v)` folgt `(x,y) = (u+√7v, √7v−u)`, und der Tausch von Summe und Differenz erhält beide Quadrate. Die Kalibrierung `1/8 = (1/6)(1/2)(3/2)` stimmt. Der Text behauptet keine einheitliche Einstellung für alle unendlichen Läufe. Das Faserkriterium `B = 0` ist auf der vollen direkten Summe notwendig und hinreichend.

**2 · §5.3.** Beide Präparationen haben Gesamtnorm `2β²+3`, gleichen Piloten und gleichen Eingang. Die Abbuchungen `β²−β⁶ > 0` und `−β⁶ < 0` folgen aus den Amplituden. In CL-331 sind die Vorzeichen als `full_two_debits` bewiesen. Lokale Bilanz, fehlende globale Erhaltung und offene Arbeitskalibrierung sind sauber getrennt.

**3 · §6.4.** Die Differenz der beiden Wechselzahlen teleskopiert zu `A_b − A_a`. Meine Zählung ergab `0,2320673` für beide Nebendiagonalen, die Formel `0,2320594`. Eine Markov-Eigenschaft wird nicht behauptet.

**4 · D.3.** `full_orbit_rate` hat die im Text angegebene Reihenfolge: zuerst der Mittelwert über die Blöcke, dann große `m`. Der Sonderfall `m = 0` ist richtig beschrieben. Das Hilfsbeispiel mit den Stellen `2^j` zeigt korrekt, dass eine Häufigkeitsaussage die längste Wartezeit nicht beschränkt. Die logarithmische Obergrenze ist als analytisch und nativ offen ausgewiesen.

**5 · H.2.** Bei `(X,Y) = (15/32, 1)` erhalte ich `−9/26` für `3/4` und `7/30` für `1/4`. Die Umkehrformel für `δ` stimmt.

**6 · Begleitpatch für F.** Inhaltlich in Ordnung. Er ersetzt Wiederholungen durch Verweise auf E. Meine Pflichtkorrektur zu F §5 (halbe Winkel) enthält er nicht, sie bleibt offen.

## Pflichtkorrektur

| Ort | Befund | Vorschlag |
|---|---|---|
| §§5.3, 6.4, 7, D.3, H.2 | Neue Aussagen stützen sich auf „CL-313“, „CL-327“, „CL-331“ und weitere Nummern. Nur CL-325 ist verlinkt. Was eine CL-Nummer ist, erklärt der Text nicht. Ein Leser kann den Beleg nicht öffnen. | jede Nummer beim ersten Auftreten verlinken oder in Anhang I eine kleine Tabelle mit Aussage, Status und Link ergänzen |

## Vorschlag, nicht bindend

E verweist auf ältere Fassungen von D1 (`a81b14b3`) und A (`ea92ffe2`). Die zitierten Abschnitte gibt es dort, die Aussagen stimmen. Beim Abschluss der Serie sollten alle Verweise auf die Endfassungen zeigen.

## GRENZEN

Kein vollständiger Build, kein `lake check`. Autorenskripte nur gelesen. Literaturstellen nicht neu geprüft. Aussagen über reale Experimente sind nicht Gegenstand dieses Urteils. Keine Freigabe.
